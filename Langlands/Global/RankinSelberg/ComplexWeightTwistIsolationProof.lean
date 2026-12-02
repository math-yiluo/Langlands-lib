import Langlands.Global.RankinSelberg.ComplexWeightTwistIsolationStatement

/-! # Proof of complex-place isolation by large weight twists -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

universe uV

namespace Langlands.LocalFactor.Archimedean

private def gammaPoleIndicator (z : ℂ) : ℤ := by
  classical
  exact if ∃ n : ℕ, z = -(n : ℂ) then 1 else 0

private theorem gammaPoleIndicator_eq_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    gammaPoleIndicator z = 0 := by
  classical
  refine ite_eq_right ?_
  rintro ⟨n, rfl⟩
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) hz

private theorem gammaComplex_denominator_recurrence (z : ℂ) :
    gammaComplex.denominator z =
      z / (2 * (Real.pi : ℂ)) * gammaComplex.denominator (z + 1) := by
  by_cases hz : z = 0
  · subst z
    rw [show gammaComplex.denominator 0 = 0 from (gammaComplex_isPole 0).2 ⟨0, by simp⟩]
    simp
  · change (Complex.Gammaℂ z)⁻¹ = z / (2 * (Real.pi : ℂ)) * (Complex.Gammaℂ (z + 1))⁻¹
    simp only [Complex.Gammaℂ_add_one hz, div_eq_mul_inv, mul_inv, inv_inv]
    field_simp [Real.pi_ne_zero]

private theorem order_gammaComplex_denominator (z : ℂ) :
    meromorphicOrderAt gammaComplex.denominator z = (gammaPoleIndicator z : WithTop ℤ) := by
  classical
  have regularOrder (w : ℂ) (hw : ¬ ∃ n : ℕ, w = -(n : ℂ)) :
      meromorphicOrderAt gammaComplex.denominator w = 0 := by
    have he := gammaComplex.entire.analyticAt w
    rw [he.meromorphicOrderAt_eq, he.analyticOrderAt_eq_zero.mpr
      (fun h => hw ((gammaComplex_isPole w).1 h))]
    simp
  by_cases hz : ∃ n : ℕ, z = -(n : ℂ)
  · rw [gammaPoleIndicator, ite_eq_left hz, WithTop.coe_one]
    obtain ⟨n, rfl⟩ := hz
    have shiftOrder (w : ℂ) : meromorphicOrderAt gammaComplex.denominator w =
        meromorphicOrderAt id w + meromorphicOrderAt gammaComplex.denominator (w + 1) := by
      have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      have hlinear : MeromorphicAt (fun z : ℂ => z / (2 * (Real.pi : ℂ))) w := by
        fun_prop
      have hshift : AnalyticAt ℂ (fun z => gammaComplex.denominator (z + 1)) w :=
        (gammaComplex.entire.analyticAt (w + 1)).comp (f := fun z : ℂ => z + 1) (x := w)
          (by fun_prop)
      have hcoord : MeromorphicAt (fun z : ℂ => z) w := analyticAt_id.meromorphicAt
      have h := funext gammaComplex_denominator_recurrence
      nth_rw 1 [h]
      rw [fun_meromorphicOrderAt_mul hlinear hshift.meromorphicAt,
        fun_meromorphicOrderAt_div hcoord (MeromorphicAt.const (2 * (Real.pi : ℂ)) w),
        meromorphicOrderAt_const, ite_eq_right hp, sub_zero,
        meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
      rfl
    induction n with
    | zero =>
      have h1 : meromorphicOrderAt gammaComplex.denominator 1 = 0 := by
        refine regularOrder 1 ?_
        rintro ⟨m, hm⟩
        have hre := congrArg Complex.re hm
        simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      simp [shiftOrder 0, h1]
    | succ n ih =>
      rw [shiftOrder, show -(↑(n + 1) : ℂ) + 1 = -(n : ℂ) by push_cast; ring, ih]
      have hw : (id (-(↑(n + 1) : ℂ))) ≠ 0 := by
        change -(↑(n + 1) : ℂ) ≠ 0
        exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      have hi : meromorphicOrderAt (id : ℂ → ℂ) (-(↑(n + 1) : ℂ)) = 0 := by
        rw [analyticAt_id.meromorphicOrderAt_eq, analyticAt_id.analyticOrderAt_eq_zero.mpr hw]
        simp
      rw [hi, zero_add]
  · simpa [gammaPoleIndicator, hz] using regularOrder z hz

private theorem order_complexLFactor_denominator (ds : List ComplexCharacterData) (s : ℂ) :
    meromorphicOrderAt (complexLFactor ds).denominator s =
      (((ds.map fun d => gammaPoleIndicator
        (s + (d.exponent + (d.weight.natAbs : ℂ) / 2))).sum : ℤ) : WithTop ℤ) := by
  induction ds with
  | nil => simp [ReciprocalEntire.one, meromorphicOrderAt_const]
  | cons d ds ih =>
    have hd : meromorphicOrderAt d.lFactor.denominator s =
        (gammaPoleIndicator (s + (d.exponent + (d.weight.natAbs : ℂ) / 2)) : WithTop ℤ) := by
      change meromorphicOrderAt (fun z => gammaComplex.denominator (z + _)) s = _
      rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
        order_gammaComplex_denominator]
    rw [complexLFactor_cons]
    change meromorphicOrderAt (fun z => d.lFactor.denominator z *
      (complexLFactor ds).denominator z) s = _
    rw [fun_meromorphicOrderAt_mul (d.lFactor.entire.analyticAt s).meromorphicAt
      ((complexLFactor ds).entire.analyticAt s).meromorphicAt, hd, ih]
    simp [WithTop.coe_add]

private def translatedPoleCount (xs : List ℂ) (t : ℂ) : ℤ :=
  (xs.map fun x => gammaPoleIndicator (x - t)).sum

private theorem order_complexTwistGammaQuotient (ds : List ComplexCharacterData)
    (μ : ComplexCharacterData) (hμ : μ.exponent = 0)
    (hw : ∀ d ∈ ds, 0 ≤ d.weight + μ.weight) (s : ℂ) :
    meromorphicOrderAt (complexTwistGammaQuotient ds μ) s =
      ((translatedPoleCount (ds.map ComplexCharacterData.zExponent) (-s - (μ.weight : ℂ) / 2) -
        translatedPoleCount (ds.map fun d => -d.zBarExponent)
          (s - 1 - (μ.weight : ℂ) / 2) : ℤ) : WithTop ℤ) := by
  have singleton (xs : List ComplexCharacterData) (χ : ComplexCharacterData) :
      complexPairLFactor xs [χ] = complexLFactor (xs.map fun d => d.mul χ) := by
    unfold complexPairLFactor
    apply congrArg complexLFactor
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      change d.mul χ :: complexPairBlocks ds [χ] = d.mul χ :: ds.map (fun e => e.mul χ)
      exact congrArg (List.cons (d.mul χ)) ih
  have hreflect : AnalyticAt ℂ (fun z : ℂ => 1 - z) s := by fun_prop
  have hderiv : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have horder (f : ℂ → ℂ) : meromorphicOrderAt (fun z => f (1 - z)) s =
      meromorphicOrderAt f (1 - s) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero hreflect (by rw [hderiv.deriv]; norm_num)
  let dual := complexLFactor ((ds.map ComplexCharacterData.inv).map fun d => d.mul μ.inv)
  have hdual : MeromorphicAt (fun z : ℂ => dual.denominator (1 - z)) s :=
    ((dual.entire.analyticAt (1 - s)).comp (f := fun z : ℂ => 1 - z) (x := s)
      hreflect).meromorphicAt
  unfold complexTwistGammaQuotient
  simp only [singleton]
  rw [fun_meromorphicOrderAt_div
      ((complexLFactor (ds.map fun d => d.mul μ)).entire.analyticAt s).meromorphicAt
      hdual,
    horder, order_complexLFactor_denominator, order_complexLFactor_denominator,
    ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  have natAbsCast (d : ComplexCharacterData) (hd : d ∈ ds) :
      ((d.weight + μ.weight).natAbs : ℂ) = (d.weight + μ.weight : ℤ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (hw d hd)]
  simp only [translatedPoleCount, List.map_map, Function.comp_def]
  apply congrArg ((↑) : ℤ → WithTop ℤ)
  congr 1
  · apply congrArg List.sum
    refine List.map_congr_left fun d hd => congrArg gammaPoleIndicator ?_
    change s + (d.exponent + μ.exponent + ((d.weight + μ.weight).natAbs : ℂ) / 2) = _
    rw [hμ, natAbsCast d hd, Int.cast_add, ComplexCharacterData.zExponent]
    ring
  · apply congrArg List.sum
    refine List.map_congr_left fun d hd => congrArg gammaPoleIndicator ?_
    change 1 - s + (d.inv.exponent + μ.inv.exponent +
      ((d.inv.weight + μ.inv.weight).natAbs : ℂ) / 2) = _
    simp only [d.inv_exponent, μ.inv_exponent, d.inv_weight, μ.inv_weight, ← neg_add, hμ,
      Int.natAbs_neg, natAbsCast d hd, Int.cast_add, ComplexCharacterData.zBarExponent]
    ring

private theorem gammaPoleIndicator_sub_succ (z : ℂ) :
    gammaPoleIndicator z - gammaPoleIndicator (z + 1) =
      (if z = 0 then 1 else 0) := by
  classical
  by_cases hz : z = 0
  · subst z
    have hzero : gammaPoleIndicator 0 = 1 :=
      ite_eq_left (show ∃ n : ℕ, (0 : ℂ) = -(n : ℂ) from ⟨0, by simp⟩)
    rw [zero_add, hzero, gammaPoleIndicator_eq_zero_of_re_pos (z := 1) (by simp)]
    simp
  · have hshift : (∃ n : ℕ, z = -(n : ℂ)) ↔ ∃ n : ℕ, z + 1 = -(n : ℂ) := by
      constructor
      · rintro ⟨n, hn⟩
        cases n with
        | zero => exact (hz (by simpa using hn)).elim
        | succ n => exact ⟨n, by rw [hn]; push_cast; ring⟩
      · rintro ⟨n, hn⟩
        refine ⟨n + 1, ?_⟩
        push_cast
        linear_combination hn
    simp [gammaPoleIndicator, hshift, hz]

private theorem translatedPoleCount_eq_zero_of_lt (xs : List ℂ) (t : ℂ)
    (h : ∀ x ∈ xs, t.re < x.re) : translatedPoleCount xs t = 0 := by
  unfold translatedPoleCount
  apply List.sum_eq_zero
  intro q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
  exact gammaPoleIndicator_eq_zero_of_re_pos (by simpa only [Complex.sub_re] using sub_pos.mpr (h x hx))

private theorem translatedPoleCount_sub_prev (xs : List ℂ) (t : ℂ) [DecidableEq ℂ] :
    translatedPoleCount xs t - translatedPoleCount xs (t - 1) = (xs.count t : ℤ) := by
  induction xs with
  | nil => simp [translatedPoleCount]
  | cons x xs ih =>
    change (gammaPoleIndicator (x - t) + translatedPoleCount xs t) -
        (gammaPoleIndicator (x - (t - 1)) + translatedPoleCount xs (t - 1)) = _
    rw [show x - (t - 1) = x - t + 1 by ring, add_sub_add_comm, ih,
      gammaPoleIndicator_sub_succ]
    by_cases h : x = t
    · subst x
      simp [add_comm]
    · simp [sub_eq_zero, h]

private theorem perm_of_translatedPoleCount_eq {xs ys : List ℂ}
    (h : ∀ t, translatedPoleCount xs t = translatedPoleCount ys t) : xs.Perm ys := by
  classical
  apply List.perm_iff_count.mpr
  intro t
  have hc : (xs.count t : ℤ) = (ys.count t : ℤ) := by
    rw [← translatedPoleCount_sub_prev, ← translatedPoleCount_sub_prev, h t, h (t - 1)]
  exact_mod_cast hc

private theorem sum_orders_at_samples {V : Type uV} [Fintype V] (v : V)
    (D : V → List ComplexCharacterData) (μ : V → ComplexCharacterData)
    (hμ : ∀ u, (μ u).exponent = 0) (hgap : ∀ u, u ≠ v → 2 * (μ v).weight ≤ (μ u).weight)
    (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ u d, d ∈ D u → -C ≤ d.zExponent.re ∧ d.zBarExponent.re ≤ C)
    (t : ℂ) (ht : C + |t.re| < ((μ v).weight : ℝ) / 2) :
    (∑ u, meromorphicOrderAt (complexTwistGammaQuotient (D u) (μ u))
      (-t - ((μ v).weight : ℂ) / 2)) =
      (translatedPoleCount ((D v).map ComplexCharacterData.zExponent) t : WithTop ℤ) ∧
    (∑ u, meromorphicOrderAt (complexTwistGammaQuotient (D u) (μ u))
      (1 + t + ((μ v).weight : ℂ) / 2)) =
      ((-translatedPoleCount ((D v).map fun d => -d.zBarExponent) t : ℤ) : WithTop ℤ) := by
  classical
  let k (u : V) : ℂ := ((μ u).weight : ℂ) / 2
  have kRe (u : V) : (k u).re = ((μ u).weight : ℝ) / 2 := by
    simp only [k, Complex.div_ofNat_re, Complex.intCast_re]
  have ht' : C + |t.re| < (k v).re := by rwa [kRe]
  have hk : 0 ≤ (k v).re := by linarith [abs_nonneg t.re]
  have hleft : C + t.re < (k v).re := by linarith [le_abs_self t.re]
  have hright : C - t.re < (k v).re := by linarith [neg_abs_le t.re]
  have hgap' (u : V) (hu : u ≠ v) : 2 * (k v).re ≤ (k u).re := by
    simp only [kRe]
    have h : 2 * ((μ v).weight : ℝ) ≤ ((μ u).weight : ℝ) := by exact_mod_cast hgap u hu
    linarith
  have hweight (u : V) (d : ComplexCharacterData) (hd : d ∈ D u) :
      0 ≤ d.weight + (μ u).weight := by
    have hku : (k v).re ≤ (k u).re := by
      by_cases hu : u = v
      · subst u; exact le_rfl
      · linarith [hgap' u hu]
    have hd' : (d.weight : ℝ) = d.zExponent.re - d.zBarExponent.re := by
      simp only [ComplexCharacterData.zExponent, ComplexCharacterData.zBarExponent,
        Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
      ring
    have h : 0 ≤ (d.weight : ℝ) + ((μ u).weight : ℝ) := by
      obtain ⟨hx, hy⟩ := hD u d hd
      linarith [kRe u, abs_nonneg t.re]
    exact_mod_cast h
  have orderAt (u : V) (s : ℂ) :
      meromorphicOrderAt (complexTwistGammaQuotient (D u) (μ u)) s =
        ((translatedPoleCount ((D u).map ComplexCharacterData.zExponent) (-s - k u) -
          translatedPoleCount ((D u).map fun d => -d.zBarExponent) (s - 1 - k u) : ℤ) :
          WithTop ℤ) :=
    order_complexTwistGammaQuotient (D u) (μ u) (hμ u) (hweight u) s
  have zeroCountX (u : V) {q : ℂ} (hq : q.re < -C) :
      translatedPoleCount ((D u).map ComplexCharacterData.zExponent) q = 0 := by
    apply translatedPoleCount_eq_zero_of_lt
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hq.trans_le (hD u d hd).1
  have zeroCountY (u : V) {q : ℂ} (hq : q.re < -C) :
      translatedPoleCount ((D u).map fun d => -d.zBarExponent) q = 0 := by
    apply translatedPoleCount_eq_zero_of_lt
    intro y hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    rw [Complex.neg_re]
    linarith [(hD u d hd).2]
  have sumAt (s : ℂ) (hl : C - 2 * (k v).re < s.re) (hr : s.re < 1 - C + 2 * (k v).re) :
      (∑ u, meromorphicOrderAt (complexTwistGammaQuotient (D u) (μ u)) s) =
        meromorphicOrderAt (complexTwistGammaQuotient (D v) (μ v)) s := by
    refine Finset.sum_eq_single v (fun u _ hu => ?_) (by simp)
    have hx : (-s - k u).re < -C := by
      simp only [Complex.sub_re, Complex.neg_re]
      linarith [hgap' u hu]
    have hy : (s - 1 - k u).re < -C := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [hgap' u hu]
    simp [orderAt, zeroCountX u hx, zeroCountY u hy]
  constructor
  · let s := -t - k v
    have hs : s.re = -t.re - (k v).re := by simp only [s, Complex.sub_re, Complex.neg_re]
    change (∑ u, meromorphicOrderAt (complexTwistGammaQuotient (D u) (μ u)) s) = _
    rw [sumAt s (by linarith) (by linarith), orderAt]
    have hx : -s - k v = t := by dsimp [s]; ring
    have hy : (s - 1 - k v).re < -C := by
      simp only [Complex.sub_re, Complex.one_re, hs]
      linarith
    simp [hx, zeroCountY v hy]
  · let s := 1 + t + k v
    have hs : s.re = 1 + t.re + (k v).re := by simp only [s, Complex.add_re, Complex.one_re]
    change (∑ u, meromorphicOrderAt (complexTwistGammaQuotient (D u) (μ u)) s) = _
    rw [sumAt s (by linarith) (by linarith), orderAt]
    have hx : (-s - k v).re < -C := by
      simp only [Complex.sub_re, Complex.neg_re, hs]
      linarith
    have hy : s - 1 - k v = t := by dsimp [s]; ring
    simp [hy, zeroCountX v hx]

/-- Arbitrarily large weight twists isolate the two exponent multisets at a chosen complex place. -/
theorem complexWeightTwistIsolation : ComplexWeightTwistIsolationStatement.{uV} := by
  classical
  intro V _ v A B h
  let values : Finset ℝ := Finset.univ.biUnion fun u : V =>
    ((A u ++ B u).map (fun d => max (-d.zExponent.re) d.zBarExponent.re)).toFinset
  obtain ⟨C, hC⟩ := (insert 0 values).finite_toSet.bddAbove
  have hC₀ : 0 ≤ C := hC (by simp)
  have bound (u : V) (d : ComplexCharacterData) (hd : d ∈ A u ++ B u) :
      -C ≤ d.zExponent.re ∧ d.zBarExponent.re ≤ C := by
    have hm : max (-d.zExponent.re) d.zBarExponent.re ∈ values :=
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, List.mem_toFinset.mpr (List.mem_map_of_mem hd)⟩
    have hb : max (-d.zExponent.re) d.zBarExponent.re ≤ C :=
      hC (Finset.mem_insert_of_mem hm)
    exact ⟨neg_le.mp ((le_max_left _ _).trans hb), (le_max_right _ _).trans hb⟩
  have counts (t : ℂ) :
      translatedPoleCount ((A v).map ComplexCharacterData.zExponent) t =
        translatedPoleCount ((B v).map ComplexCharacterData.zExponent) t ∧
      translatedPoleCount ((A v).map fun d => -d.zBarExponent) t =
        translatedPoleCount ((B v).map fun d => -d.zBarExponent) t := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C + |t.re|))
    obtain ⟨μ, hμ, hweight, hgap, horders⟩ := h N
    have hweight' : (N : ℝ) ≤ ((μ v).weight : ℝ) := by exact_mod_cast hweight
    have ht : C + |t.re| < ((μ v).weight : ℝ) / 2 := by linarith
    obtain ⟨hAx, hAy⟩ := sum_orders_at_samples v A μ hμ hgap C hC₀
      (fun u d hd => bound u d (List.mem_append.mpr (Or.inl hd))) t ht
    obtain ⟨hBx, hBy⟩ := sum_orders_at_samples v B μ hμ hgap C hC₀
      (fun u d hd => bound u d (List.mem_append.mpr (Or.inr hd))) t ht
    exact ⟨WithTop.coe_inj.mp (hAx.symm.trans ((horders _).trans hBx)),
      neg_injective (WithTop.coe_inj.mp (hAy.symm.trans ((horders _).trans hBy)))⟩
  refine ⟨perm_of_translatedPoleCount_eq (fun t => (counts t).1), ?_⟩
  have hp := perm_of_translatedPoleCount_eq (fun t => (counts t).2)
  simpa only [List.map_map, Function.comp_def, neg_neg] using hp.map (fun x : ℂ => -x)

end Langlands.LocalFactor.Archimedean
