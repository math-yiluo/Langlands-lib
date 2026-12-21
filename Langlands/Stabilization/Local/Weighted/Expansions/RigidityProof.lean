import Langlands.Stabilization.Local.Weighted.Expansions.Rigidity
import Langlands.Endoscopy.Weighted.LogGermRigidityProof
import Langlands.Endoscopy.Weighted.LogGerm.LeviRecursionProof
import Mathlib.Algebra.Polynomial.Roots

/-! # Power savings and constant separation for one integral root lattice -/

noncomputable section
open Filter Topology MeasureTheory Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm
open scoped Polynomial Pointwise

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- Each logarithm consumes half the remaining exponent of a power saving. -/
theorem productSaving : ProductSavingStatement.{u} := by
  intro F _ _ _ _ _ I _ S d hd f hf n α hα
  induction n with
  | zero =>
    have e : (monomial α : Torus F I → ℂ) = 1 := by ext; simp [monomial]
    rwa [e, one_mul]
  | succ n ih =>
    let β : Fin n → I → ℤ := α ∘ Fin.succ
    have e : (monomial α : Torus F I → ℂ) = monomial (fun _ : Fin 1 => α 0) * monomial β := by
      funext a
      simp [monomial, Fin.prod_univ_succ, β]
    obtain ⟨r, hr, h⟩ := ih β (fun i => hα i.succ)
    rw [sub_zero] at h
    rw [e, mul_assoc]
    refine ⟨r / 2, half_pos hr, ?_⟩
    rw [sub_zero]
    exact logError F I S d hd _ (hα 0) r hr _ h

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]

local notation "A" => residueNormalizedAbsoluteValue F
local notation "ϖ" => uniformizer F

private lemma continuous_abs : Continuous (residueNormalizedAbsoluteValue F) :=
  Plancherel.continuous_residueNormalizedAbsoluteValue F

private lemma continuous_character (α : I → ℤ) : Continuous (fun a : Torus F I => (eval α a : F)) := by
  apply Units.continuous_val.comp
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _

private lemma continuous_radius : Continuous (coordinateRadius (F := F) (I := I)) := by
  exact continuous_finsetSum _ fun i _ => continuous_abs.comp
    ((Units.continuous_val.comp (continuous_apply i)).sub continuous_const)

private lemma abs_locally {x : F} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, A y = A x := by
  have hh : Continuous (fun y => A (y - x)) := continuous_abs.comp (continuous_id.sub continuous_const)
  have hv : IsNonarchimedean (A) := residueNormalizedAbsoluteValue_add_le_max F
  filter_upwards [hh.continuousAt.eventually (gt_mem_nhds
    (show A (x - x) < A x by simpa using (A).pos hx))] with y hy
  simpa using hv.add_eq_left_of_lt (A).map_neg hy

variable [CharZero F]

-- The scalar norm calculations are the geometric-sum argument of LogGermRigidityProof.
private lemma abs_pow_near_one (m : ℕ) :
    ∀ᶠ x in 𝓝 (1 : F), A (x ^ m - 1) = A (m : F) * A (x - 1) := by
  by_cases hm : m = 0
  · simp [hm]
  have hs : Tendsto (fun x : F => ∑ i ∈ Finset.range m, x ^ i) (𝓝 1) (𝓝 (m : F)) := by
    have hc : Continuous (fun x : F => ∑ i ∈ Finset.range m, x ^ i) := by fun_prop
    simpa using hc.tendsto 1
  filter_upwards [hs.eventually (abs_locally (Nat.cast_ne_zero.mpr hm))] with x hx
  rw [← geom_sum_mul, map_mul, hx]

private lemma abs_symmetric :
    ∀ᶠ x in 𝓝 (1 : F), A (x - x⁻¹) = A (2 : F) * A (x - 1) := by
  filter_upwards [abs_pow_near_one (F := F) 2, abs_locally (one_ne_zero (α := F))] with x hx hu
  rw [map_one] at hu
  have hn : x ≠ 0 := fun h => by simp [h] at hu
  have he : (x - x⁻¹) * x = x ^ 2 - 1 := by rw [sub_mul, inv_mul_cancel₀ hn, sq]
  rw [← he, map_mul, hu, mul_one, Nat.cast_ofNat] at hx
  exact hx

private lemma abs_zpow_near_one (m : ℤ) :
    ∀ᶠ x in 𝓝 (1 : F), A (x ^ m - 1) = A (m : F) * A (x - 1) := by
  filter_upwards [abs_pow_near_one (F := F) m.natAbs, abs_locally (one_ne_zero (α := F))]
    with x hx hu
  rw [map_one] at hu
  have hn : x ≠ 0 := fun h => by simp [h] at hu
  have hi (y : F) (hy : y ≠ 0) (hy' : A y = 1) : A (y⁻¹ - 1) = A (y - 1) := by
    have he : (y⁻¹ - 1) * y = -(y - 1) := by rw [sub_mul, inv_mul_cancel₀ hy, one_mul, neg_sub]
    apply_fun (A) at he
    rwa [map_mul, hy', mul_one, (A).map_neg] at he
  rcases m.natAbs_eq with e | e
  · rw [e, zpow_natCast, Int.cast_natCast]
    exact hx
  · rw [e, zpow_neg, zpow_natCast, hi _ (pow_ne_zero _ hn) (by simp [map_pow, hu]),
      Int.cast_neg, (A).map_neg, Int.cast_natCast]
    exact hx

/-- A simultaneous integral cocharacter avoiding all the walls. -/
private lemma choose_direction (S : Finset (I → ℤ)) (hS : 0 ∉ S) :
    ∃ w : I → ℤ, ∀ α ∈ S, ∑ i, α i * w i ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert α S _ ih =>
    obtain ⟨w, hw⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    have hα : α ≠ 0 := fun e => hS (by simp [e])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
    let B (β : I → ℤ) := ∑ j, β j * w j
    obtain ⟨m, hm⟩ := ((insert α S).finite_toSet.image (fun β => -β i / B β)).exists_notMem
    refine ⟨m • w + Pi.single i 1, fun β hβ he => ?_⟩
    have eq : m * B β + β i = 0 := by
      simpa [B, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Pi.single_apply, mul_ite, mul_left_comm, Finset.mul_sum] using he
    have hzero : B β = 0 := by
      by_contra hn
      apply hm
      refine ⟨β, hβ, show -β i / B β = m from ?_⟩
      rw [← eq_neg_of_add_eq_zero_left eq, Int.mul_ediv_cancel _ hn]
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    · exact hi (by simpa [hzero] using eq)
    · exact hw β hβ hzero

omit [CharZero F] in
private lemma uniformizer_small : A ϖ < 1 := by
  rw [residueNormalizedAbsoluteValue_of_ord_one F (ord_uniformizer F)]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast residueCardinality_gt_one F)

omit [CharZero F] in
private lemma scalar_arc : ∃ b : ℕ → Fˣ, Tendsto b atTop (𝓝 1) ∧
    ∀ᶠ k in atTop, (b k : F) = 1 + ϖ ^ k := by
  classical
  have ht : Tendsto (fun k : ℕ => ϖ ^ k) atTop (𝓝 0) := by
    obtain ⟨m, he, hd, _⟩ := residueNormalizedMetric F
    have e := @tendsto_iff_dist_tendsto_zero F ℕ m.toPseudoMetricSpace
      (fun k => ϖ ^ k) atTop 0
    rw [he] at e
    apply e.mpr
    simp only [hd, sub_zero, map_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one ((A).nonneg _) uniformizer_small
  let y (k : ℕ) := 1 + ϖ ^ k
  have hy : Tendsto y atTop (𝓝 1) := by simpa [y] using ht.const_add 1
  let b (k : ℕ) : Fˣ := if hn : y k ≠ 0 then Units.mk0 (y k) hn else 1
  have hb : ∀ᶠ k in atTop, (b k : F) = y k := by
    filter_upwards [hy.eventually (eventually_ne_nhds one_ne_zero)] with k hk
    simp [b, hk]
  exact ⟨b, Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
    (hy.congr' (hb.mono fun _ e => e.symm)), hb⟩

private def intercept (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (w α : I → ℤ) : ℂ :=
  (Real.log (residueNormalizedAbsoluteValue F (2 * ((∑ i, α i * w i : ℤ) : F))) : ℂ)

/-- On this sequence the logarithms are affine in one parameter with slope one. -/
private lemma generic_arc (S : Finset (I → ℤ)) (hS : 0 ∉ S) :
    ∃ (a : ℕ → Torus F I) (w : I → ℤ) (z : ℕ → ℂ), Tendsto a atTop (𝓝 1) ∧
      Function.Injective z ∧ ∀ᶠ k in atTop, ∀ α ∈ S, eval α (a k) ≠ 1 ∧
        (Real.log (A ((eval α (a k) : F) - (eval α (a k) : F)⁻¹)) : ℂ) =
          intercept F w α + z k := by
  obtain ⟨b, hb, hb'⟩ := scalar_arc (F := F)
  obtain ⟨w, hw⟩ := choose_direction S hS
  let a (k : ℕ) (i : I) := b k ^ w i
  have ha : Tendsto a atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [a, Function.comp_def] using ((continuous_id.zpow (w i)).tendsto (1 : Fˣ)).comp hb
  have hp : 0 < A ϖ := (A).pos (uniformizer_ne_zero F)
  refine ⟨a, w, fun k => k * (Real.log (A ϖ) : ℂ), ha, ?_, ?_⟩
  · intro k l e
    have hl : (Real.log (A ϖ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_neg hp uniformizer_small).ne
    exact_mod_cast mul_right_cancel₀ hl e
  apply (eventually_all_finite S.finite_toSet).mpr
  intro α hα
  let m : ℤ := ∑ i, α i * w i
  have hm : 0 < A (m : F) := (A).pos (Int.cast_ne_zero.mpr (hw α hα))
  have ht : Tendsto (fun k => (b k : F)) atTop (𝓝 1) :=
    (Units.continuous_val.tendsto 1).comp hb
  have ht' : Tendsto (fun k => (eval α (a k) : F)) atTop (𝓝 1) := by
    simpa [eval, Function.comp_def] using ((continuous_character α).tendsto 1).comp ha
  filter_upwards [hb', ht.eventually (abs_zpow_near_one m), ht'.eventually abs_symmetric]
    with k hk he hs
  have hpow : (eval α (a k) : F) = (b k : F) ^ m := by
    rw [← Units.val_zpow_eq_zpow_val]
    congr 1
    simp only [eval, a, m, ← zpow_mul, mul_comm (w _)]
    classical
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]
  have he' : A ((eval α (a k) : F) - 1) = A (m : F) * A ϖ ^ k := by
    rw [hpow, he, hk, add_sub_cancel_left, map_pow]
  constructor
  · intro e
    have hpos : 0 < A ((eval α (a k) : F) - 1) := he'.symm ▸ mul_pos hm (pow_pos hp k)
    simp [e] at hpos
  · have htwo : 0 < A (2 : F) := (A).pos (by norm_num)
    change _ = (Real.log (A (2 * (m : F))) : ℂ) + _
    rw [hs, he', ← mul_assoc, Real.log_mul (mul_pos htwo hm).ne' (pow_pos hp k).ne',
      Real.log_pow, map_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast]

omit [CharZero F] in
/-- An integral generating list realizes the largest absolute pairing on the lattice. -/
private lemma greatest_generator (w : I → ℤ) {n : ℕ} (hn : 0 < n) (α : Fin n → I → ℤ) :
    ∃ j, IsGreatest ((fun β : I → ℤ => A (2 * ((∑ i, β i * w i : ℤ) : F))) ''
      (lattice α : Set (I → ℤ))) (A (2 * ((∑ i, α j i * w i : ℤ) : F))) := by
  let B (β : I → ℤ) := (2 : F) * ((∑ i, β i * w i : ℤ) : F)
  have hv : IsNonarchimedean (A) := residueNormalizedAbsoluteValue_add_le_max F
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j => A (B (α j)))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨j, ⟨α j, Submodule.subset_span (Set.mem_range_self _), rfl⟩, ?_⟩
  rintro _ ⟨β, hβ, rfl⟩
  change β ∈ Submodule.span ℤ (Set.range α) at hβ
  change A (B β) ≤ A (B (α j))
  induction hβ using Submodule.span_induction with
  | mem β h =>
    obtain ⟨i, rfl⟩ := h
    exact hj i (Finset.mem_univ _)
  | zero =>
    rw [show B 0 = 0 by simp [B], map_zero]
    exact (A).nonneg _
  | add β γ _ _ hb hc =>
    have he : B (β + γ) = B β + B γ := by simp [B, add_mul, Finset.sum_add_distrib, mul_add]
    rw [he]
    exact (hv _ _).trans (max_le hb hc)
  | smul m β _ hb =>
    have he : B (m • β) = (m : F) * B β := by
      simp only [B, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Int.cast_mul]
      ring
    have hm : A (m : F) ≤ 1 :=
      IsNonarchimedean.apply_intCast_le_one (by simp) (map_one _) (A).map_neg hv
    rw [he, map_mul]
    exact (mul_le_of_le_one_left ((A).nonneg _) hm).trans hb

private lemma common_intercept (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (w : I → ℤ) {S : Finset (I → ℤ)}
    {n : ℕ} (hn : 0 < n) {J} (hJ : J ∈ classes S n) :
    ∃ t : ℂ, ∀ α : Fin n → I → ℤ, lattice α = J → ∃ i, intercept F w (α i) = t := by
  classical
  obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hJ
  obtain ⟨j, hj⟩ := greatest_generator (F := F) w hn (Subtype.val ∘ β)
  refine ⟨intercept F w (β j), fun α he => ?_⟩
  obtain ⟨i, hi⟩ := greatest_generator (F := F) w hn α
  rw [he] at hi
  exact ⟨i, congrArg (fun x => (Real.log x : ℂ)) (hi.unique hj)⟩

private lemma constant_zero {S : Finset (I → ℤ)} (hS : 0 ∉ S)
    {n : ℕ} (hn : 0 < n) {J} (hJ : J ∈ classes S n) {v} (hv : v ∈ representatives F S n J)
    {c : ℂ} (hc : GenericEq S v (fun _ => c)) : c = 0 := by
  obtain ⟨a, w, z, ha, hz, hlog⟩ := generic_arc (F := F) S hS
  obtain ⟨t, ht⟩ := common_intercept F w hn hJ
  have hpoly : ∃ P : ℂ[X], P.eval (-t) = 0 ∧ ∀ᶠ k in atTop, v (a k) = P.eval (z k) := by
    unfold representatives at hv
    clear hc
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨α, hα, e, rfl⟩ := h
      obtain ⟨j, hj⟩ := ht α e
      refine ⟨∏ i, (Polynomial.C (intercept F w (α i)) + Polynomial.X), ?_, ?_⟩
      · rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      · filter_upwards [hlog] with k hk
        rw [Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun i _ => by simpa using (hk (α i) (hα.1 i)).2
    | zero => exact ⟨0, by simp, by simp⟩
    | add v u _ _ h g =>
      obtain ⟨P, hp, hp'⟩ := h
      obtain ⟨Q, hq, hq'⟩ := g
      refine ⟨P + Q, by simp [hp, hq], ?_⟩
      filter_upwards [hp', hq'] with k hk hk' using by simp [hk, hk']
    | smul b v _ h =>
      obtain ⟨P, hp, hp'⟩ := h
      refine ⟨Polynomial.C b * P, by simp [hp], ?_⟩
      filter_upwards [hp'] with k hk using by simp [hk]
  obtain ⟨P, hp, hp'⟩ := hpoly
  have he : ∀ᶠ k in atTop, P.eval (z k) = c := by
    filter_upwards [hp', hlog, ha.eventually hc] with k hk hk' hkc
    exact hk.symm.trans (hkc fun α hα => (hk' α hα).1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have heq : P = Polynomial.C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Set.Ici_infinite N).image hz.injOn).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    exact (hN k hk).trans (Polynomial.eval_C.symm)
  simpa [heq] using hp

/-- A positive-measure part of a character kernel would force it to contain the arc eventually. -/
private lemma generic_atOne (S : Finset (I → ℤ)) (hS : 0 ∉ S) :
    ∀ᶠ a in atOne F I, ∀ α ∈ S, eval α a ≠ 1 := by
  let := borel (Torus F I)
  let : BorelSpace (Torus F I) := ⟨rfl⟩
  let μ := Measure.haar (G := Torus F I)
  obtain ⟨a, w, z, ha, _, hlog⟩ := generic_arc (F := F) S hS
  obtain ⟨K, hK, hc⟩ := exists_compact_mem_nhds (1 : Torus F I)
  apply (eventually_all_finite S.finite_toSet).mpr
  intro α hα
  let E := K ∩ {x | (eval α x : F) = 1}
  have hE : IsCompact E := hK.inter_right (isClosed_eq (continuous_character α) continuous_const)
  have hnull : μ E = 0 := by
    by_contra hpos
    have he := Measure.div_mem_nhds_one_of_haar_pos_ne_top μ E hE.measurableSet
      (pos_of_ne_zero hpos) hE.measure_lt_top.ne
    obtain ⟨k, hk, hk'⟩ := ((ha.eventually (eventually_mem_set.mpr he)).and hlog).exists
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_div.mp hk
    apply (hk' α hα).1
    rw [← hxy]
    have hx' : eval α x = 1 := Units.ext hx.2
    have hy' : eval α y = 1 := Units.ext hy.2
    simpa [eval, Pi.div_apply, div_zpow, Finset.prod_div_distrib] using
      (show eval α x / eval α y = 1 by rw [hx', hy', div_one])
  have hae : ∀ᵐ x ∂μ, x ∉ E := ae_iff.mpr (by simpa)
  change ∀ᶠ x in 𝓝 1 ⊓ ae μ, eval α x ≠ 1
  filter_upwards [mem_inf_of_left hc, mem_inf_of_right hae] with x hx hn e
  exact hn ⟨hx, by simp [e]⟩

omit [CharZero F] in
private lemma log_continuous_at {S : Finset (I → ℤ)} {v} (hv : v ∈ logSpan F S)
    {x : Torus F I} (hx : ∀ α ∈ S, eval α x ≠ 1)
    (hx' : ∀ α ∈ S, (eval α x : F) ≠ -1) : ContinuousAt v x := by
  unfold logSpan at hv
  induction hv using Submodule.span_induction with
  | zero => exact continuousAt_const
  | add _ _ _ _ hv hw => exact hv.add hw
  | smul c _ _ hv => exact continuousAt_const.smul hv
  | mem v h =>
    rcases Set.mem_insert_iff.mp h with rfl | ⟨n, _, α, hα, rfl⟩
    · exact continuousAt_const
    unfold monomial
    apply tendsto_finsetProd
    intro i _
    have ht := (continuous_character (F := F) (α i)).continuousAt (x := x)
    have hn := (eval (α i) x).ne_zero
    have hdiff : (eval (α i) x : F) - (eval (α i) x : F)⁻¹ ≠ 0 := by
      intro h
      have hsq : (eval (α i) x : F) ^ 2 = 1 := by
        rw [sq, ← inv_mul_cancel₀ hn, ← sub_eq_zero.mp h]
      rcases sq_eq_one_iff.mp hsq with e | e
      · exact hx _ (hα.1 i) (Units.ext e)
      · exact hx' _ (hα.1 i) e
    exact Complex.continuous_ofReal.continuousAt.comp
      ((continuous_abs.continuousAt.comp (ht.sub (ht.inv₀ hn))).log ((A).pos hdiff).ne')

omit [CharZero F] in
private lemma domain_near {S : Finset (I → ℤ)} {c : ℝ} {x : Torus F I}
    (hx : x ∈ domain S coordinateRadius c) :
    ∀ᶠ y in 𝓝 x, y ∈ domain S coordinateRadius c := by
  apply (eventually_all_finite S.finite_toSet).mpr
  intro α hα
  exact (continuous_const.mul continuous_radius).continuousAt.eventually_lt
    (continuous_abs.comp ((continuous_character α).sub continuous_const)).continuousAt (hx α hα)

omit [CharZero F] in
private lemma dense_near {P : Torus F I → Prop} (hP : ∀ᶠ x in atOne F I, P x) :
    ∀ᶠ x in 𝓝 (1 : Torus F I), ¬ (∀ᶠ y in 𝓝 x, ¬ P y) := by
  let := borel (Torus F I)
  let : BorelSpace (Torus F I) := ⟨rfl⟩
  let μ := Measure.haar (G := Torus F I)
  change {x | P x} ∈ 𝓝 1 ⊓ ae μ at hP
  obtain ⟨U, hU, V, hV, he⟩ := Filter.mem_inf_iff.mp hP
  obtain ⟨W, hw, ho, hw1⟩ := mem_nhds_iff.mp hU
  filter_upwards [ho.mem_nhds hw1] with x hx hn
  have hbad : Vᶜ ∈ 𝓝 x := by
    filter_upwards [ho.mem_nhds hx, hn] with y hy hy' hv
    exact hy' (show y ∈ {x | P x} by rw [he]; exact ⟨hw hy, hv⟩)
  exact (Measure.measure_pos_of_mem_nhds μ hbad).ne' (ae_iff.mp hV)

/-- Upgrade the almost everywhere bound to a pointwise one for the coordinate radius,
then invoke radial uniqueness. -/
private lemma transfer_saving {S : Finset (I → ℤ)} {d : Torus F I → ℝ} (hd : IsRadius d)
    (hb : ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝 1, d a ≤ B * coordinateRadius a)
    {v f} (hv : v ∈ logSpan F S) (he : germ F I v = germ F I f)
    (hf : Equivalent S d f 0) : GenericEq S v 0 := by
  obtain ⟨hR, hu⟩ := radialUniqueness F I
  apply hu S coordinateRadius hR ⟨1, one_pos, by simp⟩ v ⟨v, hv, Eventually.of_forall fun _ _ => rfl⟩
  obtain ⟨B, hB, hnear⟩ := hb
  obtain ⟨r, hr, hs⟩ := hf
  rw [sub_zero] at hs
  refine ⟨r, hr, ?_⟩
  rw [sub_zero]
  intro c hc
  obtain ⟨C, hC, hest⟩ := hs (c / B) (div_pos hc hB)
  let D := C * B ^ r
  refine ⟨D, mul_pos hC (Real.rpow_pos_of_pos hB _), ?_⟩
  have hmajor : ∀ᶠ a in atOne F I, a ∈ domain S coordinateRadius c →
      ‖v a‖ ≤ D * coordinateRadius a ^ r := by
    have heq : v =ᶠ[atOne F I] f := Germ.coe_eq.mp he
    have hle : atOne F I ≤ 𝓝 (1 : Torus F I) := inf_le_left
    filter_upwards [heq, hnear.filter_mono hle, hest.filter_mono hle] with a ha hb' hest' hdom
    have hd' : a ∈ domain S d (c / B) := by
      intro α hα
      calc
        _ ≤ (c / B) * (B * coordinateRadius a) :=
          mul_le_mul_of_nonneg_left hb' (div_pos hc hB).le
        _ = c * coordinateRadius a := by rw [← mul_assoc, div_mul_cancel₀ _ hB.ne']
        _ < _ := hdom α hα
    rw [ha]
    calc
      _ ≤ C * d a ^ r := hest' hd'
      _ ≤ C * (B * coordinateRadius a) ^ r :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd.1 a) hb' hr.le) hC.le
      _ = D * coordinateRadius a ^ r := by rw [Real.mul_rpow hB.le (hR.1 a), ← mul_assoc]
  have havoid : ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ α ∈ S, (eval α a : F) ≠ -1 := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro α _
    exact (continuous_character α).continuousAt.eventually
      (eventually_ne_nhds (by simp [eval]; norm_num))
  filter_upwards [dense_near hmajor, havoid] with x hx hn hdom
  have hgen : ∀ α ∈ S, eval α x ≠ 1 := by
    intro α hα e
    have hpos := lt_of_le_of_lt (mul_nonneg hc.le (hR.1 x)) (hdom α hα)
    simp [e] at hpos
  by_contra! hlt
  have hlt' : ∀ᶠ y in 𝓝 x, D * coordinateRadius y ^ r < ‖v y‖ :=
    (continuousAt_const.mul (continuous_radius.continuousAt.rpow_const (Or.inr hr.le))).eventually_lt
      (log_continuous_at hv hgen hn).norm hlt
  apply hx
  filter_upwards [domain_near hdom, hlt'] with y hy hy' h
  exact hy'.not_ge (h hy)

private lemma germ_of_generic {S : Finset (I → ℤ)} (hS : 0 ∉ S)
    {v : Torus F I → ℂ} (hv : GenericEq S v 0) : germ F I v = 0 := by
  rw [← map_zero (germ F I)]
  apply Germ.coe_eq.mpr
  have hle : atOne F I ≤ 𝓝 (1 : Torus F I) := inf_le_left
  filter_upwards [hv.filter_mono hle, generic_atOne S hS] with x hx hg using hx hg

/-- A power saving for any representative forces the Haar germ in the logarithmic span to vanish. -/
theorem germUniqueness : GermUniquenessStatement.{u} := by
  rintro K _ _ _ _ _ J _ S hS d hd hb f ⟨v, hv, he⟩ hf
  rw [← he]
  exact germ_of_generic hS (transfer_saving hd hb hv he hf)

/-- One positive-length lattice class separates constants in every residue characteristic. -/
theorem classSeparation : ClassSeparationStatement.{u} := by
  rintro K _ _ _ _ _ I _ S hS d hd hb n hn J hJ f ⟨v, hv, he⟩ c hf
  let g : Torus K I → ℂ := fun _ => c
  have hv' : v ∈ logSpan K S := by
    apply Submodule.span_mono (R := ℂ) (s := {u | ∃ α : Fin n → I → ℤ,
      Permitted S α ∧ lattice α = J ∧ u = monomial α}) _ hv
    rintro _ ⟨α, hα, _, rfl⟩
    exact Set.mem_insert_of_mem _ ⟨n, hn, α, hα, rfl⟩
  have hg : g ∈ logSpan K S := by
    have h1 : (1 : Torus K I → ℂ) ∈ logSpan K S := Submodule.subset_span (Set.mem_insert _ _)
    simpa [g, Pi.smul_def] using (logSpan K S).smul_mem c h1
  have he' : germ K I (v - g) = germ K I (f - g) := by simp only [map_sub, he]
  have hf' : Equivalent S d (f - g) 0 := by
    unfold Equivalent
    rw [sub_zero]
    exact hf
  have h := transfer_saving hd hb ((logSpan K S).sub_mem hv' hg) he' hf'
  have hc : c = 0 := by
    apply constant_zero hS hn hJ hv
    filter_upwards [h] with x hx hx'
    exact sub_eq_zero.mp (hx hx')
  have hzero := germ_of_generic hS h
  refine ⟨?_, hc⟩
  rw [← he]
  rwa [show g = 0 from funext (fun _ => hc), sub_zero] at hzero

/-- The three analytic assertions of Mœglin and Waldspurger II.3.1 in split coordinates. -/
theorem rigidity : RigidityStatement.{u} :=
  ⟨productSaving, germUniqueness, classSeparation⟩

end Langlands.Stabilization.Local.Weighted.Expansions
