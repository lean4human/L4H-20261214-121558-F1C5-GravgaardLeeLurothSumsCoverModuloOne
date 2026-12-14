import Target

open scoped Pointwise
open Set

private noncomputable def lurothTerm (digits : ℕ → ℕ) (n : ℕ) : ℝ :=
  ((digits n : ℝ) * (Finset.range n).prod (fun j =>
    (digits j : ℝ) * ((digits j : ℝ) - 1)))⁻¹

private def lurothSet (k : ℕ) : Set ℝ :=
  {x | ∃ digits : ℕ → ℕ, (∀ n, 2 ≤ digits n ∧ digits n ≤ k) ∧
    HasSum (lurothTerm digits) x}

private theorem denominator_bound (digits : ℕ → ℕ) (h : ∀ i, 2 ≤ digits i) (n : ℕ) :
    (2 : ℝ) * 2 ^ n ≤ (digits n : ℝ) * (∏ i ∈ Finset.range n,
      (digits i : ℝ) * ((digits i : ℝ) - 1)) := by
  have hDigit (i : ℕ) : (2 : ℝ) ≤ (digits i : ℝ) := by exact_mod_cast h i
  have hfactor (i : ℕ) : (2 : ℝ) ≤ (digits i : ℝ) * ((digits i : ℝ)-1) := by
    nlinarith [hDigit i, mul_nonneg (sub_nonneg.mpr (hDigit i)) (by linarith [hDigit i] :
      0 ≤ (digits i : ℝ)-1)]
  have hp : (2 : ℝ)^n ≤ ∏ i ∈ Finset.range n, (digits i : ℝ) * ((digits i : ℝ)-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (hfactor n) (by norm_num) ((by positivity : (0 : ℝ) ≤ 2^n).trans ih)
  exact mul_le_mul (hDigit n) hp (by positivity) (by linarith [hDigit n])

private theorem term_bound (digits : ℕ → ℕ) (h : ∀ i, 2 ≤ digits i) (n : ℕ) :
    0 ≤ lurothTerm digits n ∧ lurothTerm digits n ≤ (1 : ℝ) / 2 / 2^n := by
  have hb := denominator_bound digits h n
  have hp : 0 < (2 : ℝ) * 2^n := by positivity
  have hden := hp.trans_le hb
  unfold lurothTerm
  constructor
  · exact inv_nonneg.mpr hden.le
  · rw [div_div, one_div]
    exact (inv_le_inv₀ hden hp).mpr hb

private theorem terms_summable (digits : ℕ → ℕ) (h : ∀ i, 2 ≤ digits i) :
    Summable (lurothTerm digits) :=
  Summable.of_nonneg_of_le (fun n => (term_bound digits h n).1)
    (fun n => (term_bound digits h n).2) (hasSum_geometric_two' 1).summable

private def digitsOf {k : ℕ} (p : ℕ → Fin (k-1)) (n : ℕ) : ℕ := (p n).val + 2

private theorem digitsOf_valid {k : ℕ} (p : ℕ → Fin (k-1)) (n : ℕ) :
    2 ≤ digitsOf p n ∧ digitsOf p n ≤ k := by
  have := (p n).isLt
  unfold digitsOf
  omega

private theorem lurothSet_eq_range (k : ℕ) :
    lurothSet k = Set.range (fun (p : ℕ → Fin (k-1)) => ∑' n, lurothTerm (digitsOf p) n) := by
  ext x
  constructor
  · rintro ⟨digits, h, hx⟩
    let p (n : ℕ) : Fin (k-1) := ⟨digits n - 2, by have := h n; omega⟩
    have he : digitsOf p = digits := by
      funext n
      have := (h n).1
      simp only [digitsOf, p]
      omega
    refine ⟨p, ?_⟩
    change (∑' n, lurothTerm (digitsOf p) n) = x
    rw [he, hx.tsum_eq]
  · rintro ⟨p, rfl⟩
    exact ⟨digitsOf p, digitsOf_valid p, (terms_summable _ (fun n => (digitsOf_valid p n).1)).hasSum⟩

private theorem lurothSet_compact (k : ℕ) : IsCompact (lurothSet k) := by
  rw [lurothSet_eq_range, ← Set.image_univ]
  apply isCompact_univ.image
  have hd (n : ℕ) : Continuous (fun p : ℕ → Fin (k-1) => (digitsOf p n : ℝ)) :=
    (continuous_of_discreteTopology : Continuous (fun i : Fin (k-1) => ((i.val + 2 : ℕ) : ℝ))).comp
      (continuous_apply n)
  have ht (n : ℕ) : Continuous (fun p : ℕ → Fin (k-1) => lurothTerm (digitsOf p) n) := by
    unfold lurothTerm
    apply Continuous.inv₀
    · refine (hd n).mul (continuous_finsetProd _ (fun i _ => ?_))
      exact (hd i).mul ((hd i).sub continuous_const)
    · intro p
      have hb := denominator_bound _ (fun i => (digitsOf_valid p i).1) n
      exact ne_of_gt ((by positivity : 0 < (2 : ℝ) * 2^n).trans_le hb)
  apply continuous_tsum (fun n => ht n) (hasSum_geometric_two' 1).summable
  intro n p
  obtain ⟨hn, hb⟩ := term_bound _ (fun i => (digitsOf_valid p i).1) n
  rwa [Real.norm_eq_abs, abs_of_nonneg hn]

private def putDigit (d : ℕ) (digits : ℕ → ℕ) : ℕ → ℕ
  | 0 => d
  | n+1 => digits n

private noncomputable def digitScale (d : ℕ) : ℝ := ((d : ℝ) * ((d : ℝ) - 1))⁻¹

private theorem luroth_prepend (k d : ℕ) (hd : 2 ≤ d ∧ d ≤ k)
    {x : ℝ} (hx : x ∈ lurothSet k) :
    (d : ℝ)⁻¹ + digitScale d * x ∈ lurothSet k := by
  obtain ⟨digits, h, hs⟩ := hx
  refine ⟨putDigit d digits, fun i => ?_, ?_⟩
  · cases i with
    | zero => exact hd
    | succ i => exact h i
  have hz : lurothTerm (putDigit d digits) 0 = (d : ℝ)⁻¹ := by
    simp [lurothTerm, putDigit]
  have ht (i : ℕ) :
      lurothTerm (putDigit d digits) (i+1) = digitScale d * lurothTerm digits i := by
    unfold lurothTerm digitScale
    rw [Finset.prod_range_succ']
    simp only [putDigit, mul_inv_rev]
    ac_rfl
  rw [add_comm, ← hz, ← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, add_sub_cancel_right, ht] using hs.mul_left (digitScale d)

private theorem one_mem_lurothSet {k : ℕ} (hk : 2 ≤ k) : 1 ∈ lurothSet k := by
  refine ⟨fun _ => 2, fun _ => ⟨le_rfl, hk⟩, ?_⟩
  have h (n : ℕ) : lurothTerm (fun _ => 2) n = (1 : ℝ) / 2 / 2^n := by
    unfold lurothTerm
    simp only [Nat.cast_ofNat, Finset.prod_const, Finset.card_range]
    norm_num
    rw [div_eq_mul_inv]
    ring
  rw [funext h]
  exact hasSum_geometric_two' 1



private def wordAffine : List ℕ → ℚ × ℚ
  | [] => (0, 1)
  | d :: tail =>
    let rest := wordAffine tail
    let q := (((d : ℚ) * ((d : ℚ) - 1))⁻¹)
    ((d : ℚ)⁻¹ + q * rest.1, q * rest.2)

private abbrev PrefixPair := List ℕ × List ℕ

private def offset (pair : PrefixPair) : ℚ := (wordAffine pair.1).1 + (wordAffine pair.2).1
private def scale (pair : PrefixPair) : ℚ := (wordAffine pair.1).2

private def lowerEndpoint (pair : PrefixPair) : ℚ := offset pair + scale pair
private def upperEndpoint (pair : PrefixPair) : ℚ := offset pair + 2 * scale pair

private def digitCheck (k : ℕ) (word : List ℕ) : Bool :=
  word.all (fun d => decide (2 ≤ d ∧ d ≤ k))

private def pairCheck (pair : PrefixPair) : Bool :=
  digitCheck 3 pair.1 && digitCheck 4 pair.2 &&
    decide (scale pair = (wordAffine pair.2).2 ∧ 0 < scale pair ∧ scale pair ≤ 1/2)

private def sweep : ℚ → List PrefixPair → Bool
  | start, [] => decide (2 ≤ start)
  | start, pair :: rest =>
    decide (lowerEndpoint pair ≤ start) && sweep (upperEndpoint pair) rest

private theorem sweep_correct (pairs : List PrefixPair) (start : ℚ)
    (checked : sweep start pairs = true) (z : ℝ)
    (hz₁ : (start : ℝ) ≤ z) (hz₂ : z < 2) :
    ∃ pair ∈ pairs, (lowerEndpoint pair : ℝ) ≤ z ∧ z ≤ (upperEndpoint pair : ℝ) := by
  induction pairs generalizing start with
  | nil =>
    simp only [sweep, decide_eq_true_eq] at checked
    have h : (2 : ℝ) ≤ (start : ℝ) := by exact_mod_cast checked
    exact (hz₂.not_ge (h.trans hz₁)).elim
  | cons pair rest ih =>
    simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at checked
    by_cases leUpper : z ≤ (upperEndpoint pair : ℝ)
    · exact ⟨pair, by simp, (by exact_mod_cast checked.1 : (lowerEndpoint pair : ℝ) ≤ (start : ℝ)) |>.trans hz₁, leUpper⟩
    · obtain ⟨next, hnext, bounds⟩ := ih (upperEndpoint pair) checked.2 (le_of_not_ge leUpper)
      exact ⟨next, by simp [hnext], bounds⟩

private def coverPairs : List PrefixPair := [
  ([2, 3], [4]),
  ([2, 3, 3], [3, 4]),
  ([3, 2, 3, 2], [2, 4, 3]),
  ([3, 3, 2, 2], [2, 3, 4]),
  ([2, 3, 3], [3, 3, 2]),
  ([3, 2, 2], [2, 4]),
  ([2, 3], [3, 2]),
  ([2, 2, 2, 3], [4, 2, 2]),
  ([2, 2, 2, 2, 3, 2, 3], [4, 2, 4, 2, 2]),
  ([3, 2, 3, 3, 2, 2, 2], [2, 2, 4, 3, 4]),
  ([2, 2, 3, 2, 3, 3], [3, 3, 2, 3, 2, 2]),
  ([2, 2, 2, 2, 2, 3, 3], [4, 3, 2, 2, 2, 2]),
  ([2, 2, 2, 2, 3, 2, 2, 2, 3], [4, 2, 4, 2, 2, 2, 2]),
  ([3, 2, 3, 2, 3, 2, 2, 2, 2], [2, 2, 4, 4, 2, 4]),
  ([2, 2, 2, 2, 3, 3, 2, 3], [4, 2, 3, 2, 3, 2, 2]),
  ([2, 2, 2, 2, 3, 3, 3, 2], [4, 2, 3, 2, 2, 4]),
  ([2, 2, 2, 2, 3, 3, 3], [4, 2, 3, 2, 2, 3]),
  ([2, 2, 2, 2, 3, 3], [4, 2, 3, 2, 2]),
  ([3, 2, 3, 2, 2, 2], [2, 2, 4, 4]),
  ([2, 2, 3, 2, 3], [3, 3, 2, 2, 2]),
  ([2, 2, 2, 2, 3, 3], [4, 2, 2, 4]),
  ([2, 2, 2, 2, 3, 3, 3], [4, 2, 2, 3, 4]),
  ([3, 2, 3, 2, 2, 2, 3, 2], [2, 2, 4, 2, 4, 3]),
  ([3, 2, 3, 2, 2, 3, 2, 2], [2, 2, 4, 2, 3, 4]),
  ([2, 2, 2, 2, 3, 3, 3], [4, 2, 2, 3, 3, 2]),
  ([3, 2, 3, 2, 2, 2, 2], [2, 2, 4, 2, 4]),
  ([2, 2, 2, 2, 3, 3], [4, 2, 2, 3, 2]),
  ([2, 2, 2, 2, 2, 3, 3], [4, 2, 4, 2, 2]),
  ([2, 2, 2, 2, 3, 2, 2, 2, 3], [4, 2, 2, 4, 2, 2, 2]),
  ([3, 2, 3, 2, 2, 2, 3, 2, 2], [2, 2, 4, 2, 2, 3, 4]),
  ([2, 2, 2, 2, 3, 2, 3, 3], [4, 2, 2, 3, 2, 3, 2]),
  ([3, 2, 3, 2, 2, 2, 2, 2], [2, 2, 4, 2, 2, 4]),
  ([2, 2, 2, 2, 3, 2, 3], [4, 2, 2, 3, 2, 2]),
  ([2, 2, 2, 2, 3, 3, 2], [4, 2, 2, 2, 4]),
  ([2, 2, 2, 2, 3, 3], [4, 2, 2, 2, 3]),
  ([2, 2, 2, 2, 3], [4, 2, 2, 2]),
  ([3, 2, 3, 2, 2], [2, 2, 3, 4]),
  ([2, 2, 3, 3], [3, 2, 3, 2]),
  ([3, 2, 2, 2], [2, 2, 4]),
  ([2, 2, 3], [3, 2, 2]),
  ([2, 3, 2], [2, 4]),
  ([2, 3], [2, 3]),
  ([2], [2])
]

private theorem coverPairs_checks : coverPairs.all pairCheck = true := by
  decide +kernel
private theorem coverPairs_sweep : sweep 1 coverPairs = true := by
  decide +kernel

private theorem coverPairs_cover {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 2) :
    ∃ pair ∈ coverPairs,
      z ∈ Icc (lowerEndpoint pair : ℝ) (upperEndpoint pair : ℝ) := by
  by_cases hzTop : z = 2
  · subst z
    refine ⟨([2], [2]), by simp [coverPairs], ?_⟩
    norm_num [lowerEndpoint, upperEndpoint, offset, scale, wordAffine]
  · exact sweep_correct coverPairs 1 coverPairs_sweep z (by simpa using hz.1) (lt_of_le_of_ne hz.2 hzTop)

private theorem coverPairs_properties {pair : PrefixPair} (h : pair ∈ coverPairs) :
    (∀ d ∈ pair.1, 2 ≤ d ∧ d ≤ 3) ∧ (∀ d ∈ pair.2, 2 ≤ d ∧ d ≤ 4) ∧
      scale pair = (wordAffine pair.2).2 ∧ 0 < scale pair ∧ scale pair ≤ 1/2 := by
  have hchecked := List.all_eq_true.mp coverPairs_checks pair h
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq] at hchecked
  obtain ⟨⟨hL,hR⟩, hu⟩ := hchecked
  exact ⟨fun d hd => of_decide_eq_true (List.all_eq_true.mp hL d hd),
    fun d hd => of_decide_eq_true (List.all_eq_true.mp hR d hd), hu⟩


private theorem word_maps_lurothSet (k : ℕ) (word : List ℕ)
    (h : ∀ d ∈ word, 2 ≤ d ∧ d ≤ k) {x : ℝ} (hx : x ∈ lurothSet k) :
    ((wordAffine word).1 : ℝ) + ((wordAffine word).2 : ℝ) * x ∈ lurothSet k := by
  induction word with
  | nil => simpa [wordAffine] using hx
  | cons d tail ih =>
    have hd : 2 ≤ d ∧ d ≤ k := h d (by simp)
    have hTail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have got := luroth_prepend k d hd hTail
    convert got using 1
    simp only [wordAffine, Rat.cast_add, Rat.cast_mul, Rat.cast_inv, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, digitScale]
    ring

private noncomputable def lurothSum : Set ℝ := lurothSet 3 + lurothSet 4

private theorem pair_maps_lurothSum {pair : PrefixPair} (h : pair ∈ coverPairs)
    {x : ℝ} (hx : x ∈ lurothSum) :
    (offset pair : ℝ) + (scale pair : ℝ) * x ∈ lurothSum := by
  obtain ⟨had, hbd, hs, _, _⟩ := coverPairs_properties h
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  let a' := ((wordAffine pair.1).1 : ℝ) + ((wordAffine pair.1).2 : ℝ) * a
  let b' := ((wordAffine pair.2).1 : ℝ) + ((wordAffine pair.2).2 : ℝ) * b
  refine ⟨a', word_maps_lurothSet 3 pair.1 had ha,
    b', word_maps_lurothSet 4 pair.2 hbd hb, ?_⟩
  simp only [a', b', offset, Rat.cast_add]
  have hs' : ((wordAffine pair.2).2 : ℝ) = (scale pair : ℝ) := by rw [hs]
  rw [hs']
  change _ + (scale pair : ℝ) * a + (_ + (scale pair : ℝ) * b) = _
  ring

private theorem cover_preimage {z : ℝ} (hz : z ∈ Icc (1 : ℝ) 2) :
    ∃ pair ∈ coverPairs, ∃ y ∈ Icc (1 : ℝ) 2,
      z = (offset pair : ℝ) + (scale pair : ℝ) * y := by
  obtain ⟨pair, hPair, bounds⟩ := coverPairs_cover hz
  have hs : 0 < (scale pair : ℝ) := by
    exact_mod_cast (coverPairs_properties hPair).2.2.2.1
  obtain ⟨lo, hi⟩ := bounds
  simp only [lowerEndpoint, upperEndpoint, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] at lo hi
  refine ⟨pair, hPair, (z - (offset pair : ℝ)) / (scale pair : ℝ), ⟨?_, ?_⟩, ?_⟩
  · apply (le_div_iff₀ hs).2
    linarith
  · apply (div_le_iff₀ hs).2
    linarith
  · field_simp [hs.ne']
    ring

private theorem two_mem_lurothSum : (2 : ℝ) ∈ lurothSum :=
  ⟨1, one_mem_lurothSet (by decide), 1, one_mem_lurothSet (by decide), by norm_num⟩

private theorem approximate_lurothSum (n : ℕ) (z : ℝ) (hz : z ∈ Icc (1 : ℝ) 2) :
    ∃ x ∈ lurothSum, |z - x| ≤ (1 / 2 : ℝ)^n := by
  induction n generalizing z with
  | zero =>
    refine ⟨2, two_mem_lurothSum, ?_⟩
    rw [pow_zero, abs_le]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  | succ n ih =>
    obtain ⟨pair, hpair, y, hy, rfl⟩ := cover_preimage hz
    obtain ⟨x, hx, hnear⟩ := ih y hy
    refine ⟨(offset pair : ℝ) + (scale pair : ℝ) * x, pair_maps_lurothSum hpair hx, ?_⟩
    have he :
        (offset pair : ℝ) + (scale pair : ℝ) * y -
            ((offset pair : ℝ) + (scale pair : ℝ) * x) =
          (scale pair : ℝ) * (y - x) := by ring
    obtain ⟨_, _, _, hpos, hsmall⟩ := coverPairs_properties hpair
    have hpos' : 0 < (scale pair : ℝ) := by exact_mod_cast hpos
    have hsmall' : (scale pair : ℝ) ≤ (1/2 : ℝ) := by
      have casted : (scale pair : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hsmall
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using casted
    rw [he, abs_mul, abs_of_pos hpos', pow_succ, mul_comm ((1 / 2 : ℝ) ^ n)]
    exact mul_le_mul hsmall' hnear (abs_nonneg _) (by norm_num)

private theorem interval_subset_lurothSum : Icc (1 : ℝ) 2 ⊆ lurothSum := by
  have hclosed : IsClosed lurothSum := ((lurothSet_compact 3).add (lurothSet_compact 4)).isClosed
  intro z hz
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hlim : Filter.Tendsto (fun n : ℕ => (1/2 : ℝ)^n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨x, hx, hnear⟩ := approximate_lurothSum n z hz
  exact ⟨x, hx, by rw [Real.dist_eq]; exact hnear.trans_lt hn⟩

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ r : ℝ, ∃ x ∈ lurothSet 3, ∃ y ∈ lurothSet 4, ∃ m : ℤ, x + y = r + (m : ℝ)
  intro r
  have h₁ := Int.floor_le r
  have h₂ := Int.lt_floor_add_one r
  have hInterval : r + ((1 - ⌊r⌋ : ℤ) : ℝ) ∈ Icc (1 : ℝ) 2 := by
    push_cast
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := interval_subset_lurothSum hInterval
  exact ⟨x, hx, y, hy, 1 - ⌊r⌋, hxy⟩
