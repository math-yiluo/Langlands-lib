import Langlands.Endoscopy.Weighted.LogGermRigidity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-! # Rigidity of logarithmic germs on split tori

The radial orbit and the root arc both give polynomial restrictions. Their
values at zero recover, respectively, the starting value and the constant term.
-/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField
open scoped Polynomial NNReal nonZeroDivisors

namespace Langlands.Endoscopy.Weighted.LogGerm

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I]

local notation "A" => residueNormalizedAbsoluteValue F
local notation "p" => residueChar F

private lemma tendsto_abs_iff {X : Type*} {l : Filter X} {f : X → F} {x : F} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i => A (f i - x)) l (𝓝 0) := by
  obtain ⟨m, ht, hd, _⟩ := residueNormalizedMetric F
  have h := @tendsto_iff_dist_tendsto_zero F X m.toPseudoMetricSpace f l x
  rw [ht] at h
  simpa only [hd] using h

private lemma abs_ball {P : F → Prop} (h : ∀ᶠ x in 𝓝 (1 : F), P x) :
    ∃ ε > 0, ∀ ⦃x : F⦄, A (x - 1) < ε → P x := by
  obtain ⟨m, ht, hd, _⟩ := residueNormalizedMetric F
  have e := @Metric.eventually_nhds_iff F m.toPseudoMetricSpace 1 P
  rw [ht] at e
  simpa only [hd] using e.mp h

private lemma abs_locally {x : F} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, A y = A x := by
  have ht := tendsto_abs_iff.mp (tendsto_id (α := F) (x := 𝓝 x))
  have hna : IsNonarchimedean A := residueNormalizedAbsoluteValue_add_le_max F
  filter_upwards [ht.eventually (gt_mem_nhds ((A).pos hx))] with y hy
  simpa using hna.add_eq_left_of_lt (A).map_neg hy

private lemma abs_prime_lt : A (p : F) < 1 := by
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  have h := (WithZeroMulInt.toNNReal_strictMono hq)
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono
      (valuation_residueChar_lt_one F))
  rw [map_one, map_one] at h
  exact NNReal.coe_lt_coe.mpr h

private lemma abs_nat_unit {m : ℕ} (hm : ¬p ∣ m) : A (m : F) = 1 := by
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  change (↑(WithZeroMulInt.toNNReal hq.ne_zero
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
      (ValuativeRel.valuation F (m : F)))) : ℝ) = 1
  rw [valuation_natCast_eq_one F hm, map_one, map_one, NNReal.coe_one]

private lemma zero_of_poly_limit (P : ℂ[X])
    (h : Tendsto (fun k : ℕ => ‖P.eval (k : ℂ)‖) atTop (𝓝 0)) : P.eval 0 = 0 := by
  by_cases hd : 0 < P.degree
  · have hz : Tendsto (fun k : ℕ => ‖(k : ℂ)‖) atTop atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
    exact False.elim (not_tendsto_atTop_of_tendsto_nhds h (P.tendsto_norm_atTop hd hz))
  · rw [Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hd)] at h ⊢
    simp only [Polynomial.eval_C] at h ⊢
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

variable [CharZero F]

private lemma abs_prime_pos : 0 < A (p : F) :=
  (A).pos (Nat.cast_ne_zero.mpr (residueChar_prime F).ne_zero)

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

/-- One ball works for every iterate, since taking the `p`-th power contracts it. -/
private lemma orbit_abs : ∀ᶠ x in 𝓝 (1 : F), ∀ k : ℕ,
    A (x ^ (p ^ k) - 1) = A (p : F) ^ k * A (x - 1) ∧
    A (x ^ (p ^ k) - (x ^ (p ^ k))⁻¹) = A (2 : F) * A (x ^ (p ^ k) - 1) := by
  obtain ⟨ε, hε, h⟩ := abs_ball ((abs_pow_near_one (F := F) p).and abs_symmetric)
  have ht := tendsto_abs_iff.mp (tendsto_id (x := 𝓝 (1 : F)))
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with x hx
  have hb (k : ℕ) : A (p : F) ^ k * A (x - 1) < ε :=
    lt_of_le_of_lt (mul_le_of_le_one_left ((A).nonneg _) (pow_le_one₀
      (abs_prime_pos (F := F)).le abs_prime_lt.le)) hx
  have he (k : ℕ) : A (x ^ (p ^ k) - 1) = A (p : F) ^ k * A (x - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, (h (ih.trans_lt (hb k))).1, ih, pow_succ']
      ring
  exact fun k => ⟨he k, (h ((he k).trans_lt (hb k))).2⟩

omit [CharZero F] in
private lemma tendsto_eval (α : I → ℤ) : Tendsto (eval (F := F) α) (𝓝 1) (𝓝 1) := by
  have hc : Continuous (eval (F := F) α) := by
    unfold eval
    exact continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _
  simpa [eval] using hc.tendsto 1

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private lemma eval_pow (α : I → ℤ) (a : Torus F I) (n : ℕ) : eval α (a ^ n) = eval α a ^ n := by
  unfold eval
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  simpa using zpow_comm (a i) (n : ℤ) (α i)

omit [CharZero F] in
private lemma radius_spec : IsRadius (coordinateRadius (F := F) (I := I)) := by
  refine ⟨fun a => Finset.sum_nonneg fun _ _ => (A).nonneg _, ?_⟩
  have ht (i : I) : Tendsto (fun a : Torus F I => A ((a i : F) - 1)) (𝓝 1) (𝓝 0) :=
    tendsto_abs_iff.mp ((Units.continuous_val.comp (continuous_apply i)).tendsto 1)
  unfold coordinateRadius
  simpa using tendsto_finsetSum Finset.univ (fun i _ => ht i)

private lemma radial_coordinates : ∀ᶠ a in 𝓝 (1 : Torus F I),
    Tendsto (fun k : ℕ => a ^ (p ^ k)) atTop (𝓝 1) ∧
    ∀ k : ℕ, coordinateRadius (a ^ (p ^ k)) = A (p : F) ^ k * coordinateRadius a := by
  have hall : ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ i : I, ∀ k : ℕ,
      A (((a ^ (p ^ k)) i : F) - 1) = A (p : F) ^ k * A ((a i : F) - 1) := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun a : Torus F I => (a i : F)) (𝓝 1) (𝓝 1) :=
      (Units.continuous_val.comp (continuous_apply i)).tendsto 1
    filter_upwards [ht.eventually orbit_abs] with a ha k
    simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val] using (ha k).1
  filter_upwards [hall] with a ha
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    apply Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
    apply tendsto_abs_iff.mpr
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_prime_pos (F := F)).le
      abs_prime_lt).mul_const (A ((a i : F) - 1))
    rw [zero_mul] at h
    exact h.congr (fun k => (ha i k).symm)
  · intro k
    simp only [coordinateRadius, Finset.mul_sum, ha]

private def rootLog (α : I → ℤ) (a : Torus F I) : ℝ :=
  Real.log (A ((eval α a : F) - (eval α a : F)⁻¹))

private lemma radial_roots (S : Finset (I → ℤ)) :
    ∀ᶠ a in 𝓝 (1 : Torus F I), ∀ α ∈ S, eval α a ≠ 1 → ∀ k : ℕ,
      A ((eval α (a ^ (p ^ k)) : F) - 1) = A (p : F) ^ k * A ((eval α a : F) - 1) ∧
      rootLog α (a ^ (p ^ k)) = rootLog α a + Real.log (A (p : F)) * k := by
  apply (eventually_all_finite S.finite_toSet).mpr
  intro α _
  have ht : Tendsto (fun a : Torus F I => (eval α a : F)) (𝓝 1) (𝓝 1) :=
    (Units.continuous_val.tendsto 1).comp (tendsto_eval α)
  filter_upwards [ht.eventually orbit_abs] with a ha hne k
  have hx : 0 < A ((eval α a : F) - 1) :=
    (A).pos (sub_ne_zero.mpr fun he => hne (Units.ext he))
  have hs : A ((eval α a : F) - (eval α a : F)⁻¹) = A (2 : F) * A ((eval α a : F) - 1) := by
    simpa using (ha 0).2
  unfold rootLog
  rw [eval_pow, Units.val_pow_eq_pow_val]
  refine ⟨(ha k).1, ?_⟩
  have he : A (2 : F) * (A (p : F) ^ k * A ((eval α a : F) - 1)) =
      A (p : F) ^ k * (A (2 : F) * A ((eval α a : F) - 1)) := mul_left_comm _ _ _
  rw [(ha k).2, (ha k).1, hs, he, Real.log_mul
    (pow_ne_zero _ (abs_prime_pos (F := F)).ne')
    (mul_ne_zero ((A).pos two_ne_zero).ne' hx.ne'), Real.log_pow]
  ring

section Restriction
omit [CharZero F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype I] in
/-- Track the polynomial value at zero by a linear functional on representatives. -/
private lemma restrict_span (G : Set (Torus F I → ℂ)) (a : ℕ → Torus F I)
    (φ : (Torus F I → ℂ) →ₗ[ℂ] ℂ)
    (hg : ∀ v ∈ G, ∃ P : ℂ[X], P.eval 0 = φ v ∧ ∀ᶠ k : ℕ in atTop, v (a k) = P.eval (k : ℂ))
    {v} (hv : v ∈ Submodule.span ℂ G) :
    ∃ P : ℂ[X], P.eval 0 = φ v ∧ ∀ᶠ k : ℕ in atTop, v (a k) = P.eval (k : ℂ) := by
  induction hv using Submodule.span_induction with
  | mem v h => exact hg v h
  | zero => exact ⟨0, by simp, by simp⟩
  | add v w _ _ h g =>
    obtain ⟨P, hp, hp'⟩ := h
    obtain ⟨Q, hq, hq'⟩ := g
    refine ⟨P + Q, by simp [hp, hq], ?_⟩
    filter_upwards [hp', hq'] with k hk hk' using by simp [hk, hk']
  | smul c v _ h =>
    obtain ⟨P, hp, hp'⟩ := h
    refine ⟨Polynomial.C c * P, by simp [hp], ?_⟩
    filter_upwards [hp'] with k hk using by simp [hk]

private lemma restrict_product {S : Finset (I → ℤ)} (a : ℕ → Torus F I)
    (b s : (I → ℤ) → ℝ)
    (h : ∀ᶠ k in atTop, ∀ α ∈ S, rootLog α (a k) = b α + s α * k)
    {n : ℕ} {α : Fin n → I → ℤ} (ha : Permitted S α) :
    ∃ P : ℂ[X], P.eval 0 = ∏ i, (b (α i) : ℂ) ∧
      ∀ᶠ k : ℕ in atTop, monomial α (a k) = P.eval (k : ℂ) := by
  refine ⟨∏ i, (Polynomial.C (b (α i) : ℂ) + Polynomial.C (s (α i) : ℂ) * Polynomial.X),
    by simp [Polynomial.eval_prod], ?_⟩
  filter_upwards [h] with k hk
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ => by
    change (rootLog (α i) (a k) : ℂ) = _
    simp [hk (α i) (ha.1 i)]

end Restriction

omit [CharZero F] in
private lemma radial_restriction {S : Finset (I → ℤ)} (a : Torus F I)
    (ha : ∀ k : ℕ, ∀ α ∈ S, rootLog α (a ^ (p ^ k)) = rootLog α a + Real.log (A (p : F)) * k)
    {v} (hv : v ∈ logSpan F S) :
    ∃ P : ℂ[X], P.eval 0 = v a ∧ ∀ᶠ k : ℕ in atTop, v (a ^ (p ^ k)) = P.eval (k : ℂ) := by
  refine restrict_span _ (fun k => a ^ (p ^ k)) (LinearMap.proj a) ?_ hv
  intro w hw
  rcases Set.mem_insert_iff.mp hw with rfl | ⟨n, _, α, hα, rfl⟩
  · exact ⟨1, by simp, by simp⟩
  · exact restrict_product (fun k => a ^ (p ^ k)) (fun β => rootLog β a)
      (fun _ => Real.log (A (p : F))) (Eventually.of_forall ha) hα

omit [CharZero F] in
/-- Choose a domain after fixing the starting point, even for an empty root set. -/
private lemma domain_parameter {S : Finset (I → ℤ)} {a : Torus F I}
    (h : ∀ α ∈ S, eval α a ≠ 1) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ α ∈ S, c * B < A ((eval α a : F) - 1) := by
  have he : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ α ∈ S, c * B < A ((eval α a : F) - 1) := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro α hα
    have hp := (A).pos (sub_ne_zero.mpr (show (eval α a : F) ≠ 1 from
      fun he => h α hα (Units.ext he)))
    have ht := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0)
    have ht' : Tendsto (fun c : ℝ => c * B) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left ht).mul_const B
    exact ht'.eventually (gt_mem_nhds hp)
  have hm : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  exact (hm.and he).exists

/-- Power-saving decay on each admissible domain forces generic vanishing. -/
theorem radialUniqueness : RadialUniquenessStatement.{u} := by
  intro K _ _ _ _ _ J _
  refine ⟨radius_spec, ?_⟩
  rintro S d hd ⟨B, _, hB⟩ u ⟨v, hv, he⟩ ⟨r, hr, hs⟩
  rw [sub_zero] at hs
  filter_upwards [radial_coordinates, radial_roots S, he] with a ha hroot hue hgen
  let q := residueChar K
  let N := residueNormalizedAbsoluteValue K
  obtain ⟨c, hc, hc'⟩ := domain_parameter hgen (B * coordinateRadius a)
  obtain ⟨C, _, hC⟩ := hs c hc
  obtain ⟨P, hp, hp'⟩ := radial_restriction a
    (fun k α hα => (hroot α hα (hgen α hα) k).2) hv
  rw [hue hgen, ← hp]
  apply zero_of_poly_limit
  have ht := ((hd.2.comp ha.1).rpow_const (Or.inr hr.le)).const_mul C
  rw [Real.zero_rpow hr.ne', mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun k => norm_nonneg _) ?_
  filter_upwards [ha.1.eventually hB, ha.1.eventually hC, ha.1.eventually he, hp']
    with k hb hk heq hpoly
  have hdom : a ^ (q ^ k) ∈ domain S d c := by
    intro α hα
    refine (mul_le_mul_of_nonneg_left hb hc.le).trans_lt ?_
    rw [ha.2 k, (hroot α hα (hgen α hα) k).1]
    calc
      _ = N (q : K) ^ k * (c * (B * coordinateRadius a)) := by dsimp [N, q]; ring
      _ < _ := mul_lt_mul_of_pos_left (hc' α hα) (pow_pos abs_prime_pos k)
  have hg : ∀ α ∈ S, eval α (a ^ (q ^ k)) ≠ 1 := by
    intro α hα h1
    have hlt := hdom α hα
    rw [h1, Units.val_one, sub_self, map_zero] at hlt
    exact (not_lt_of_ge (mul_nonneg hc.le (hd.1 _))) hlt
  rw [← hpoly, ← heq hg]
  exact hk hdom

section Dual

variable {r : ℕ}

/-- Extend the coordinate maps of the independent family and clear the denominators. -/
private lemma integral_dual {Δ : Fin r → I → ℤ}
    (h : LinearIndependent ℚ (fun j i => (Δ j i : ℚ))) :
    ∃ (D : ℤ) (w : Fin r → I → ℤ), D ≠ 0 ∧ ∀ (α : I → ℤ) (c : Fin r → ℤ),
      (∀ i, α i = ∑ j, c j * Δ j i) → ∀ j, ∑ i, w j i * α i = D * c j := by
  classical
  let v : Fin r → I → ℚ := fun j i => (Δ j i : ℚ)
  obtain ⟨g, hg⟩ := h.repr.exists_extend
  have hg' (j : Fin r) : g (v j) = Finsupp.single j 1 := by
    let x : Submodule.span ℚ (Set.range v) := ⟨v j, Submodule.subset_span ⟨j, rfl⟩⟩
    exact (LinearMap.congr_fun hg x).trans (h.repr_eq_single j x rfl)
  let e := Pi.basisFun ℚ I
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰
    (fun t : Fin r × I => g (e t.2) t.1)
  have hw (j : Fin r) (i : I) : ∃ z : ℤ, (z : ℚ) = (D.val : ℚ) * g (e i) j := by
    obtain ⟨z, hz⟩ := hD (j, i)
    exact ⟨z, by simpa [zsmul_eq_mul] using hz⟩
  choose w hw using hw
  refine ⟨D.val, w, nonZeroDivisors.ne_zero D.property, ?_⟩
  intro α c hc j
  let x : I → ℚ := fun i => α i
  have hx : x = ∑ l, (c l : ℚ) • v l := by
    ext i
    simp [x, hc, Finset.sum_apply, v]
  have hgj : g x j = (c j : ℚ) := by
    rw [hx]
    simp [map_sum, hg', Finsupp.finsetSum_apply, Finsupp.single_apply]
  have he : ∑ i, (α i : ℚ) • e i = x := by
    simpa only [e, Pi.basisFun_repr, x] using e.sum_repr x
  have hsum : ∑ i, (α i : ℚ) * g (e i) j = (c j : ℚ) := by
    simpa [Finsupp.finsetSum_apply] using (congrArg (fun y => g y j) he).trans hgj
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp_rw [hw]
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private lemma eval_dual (w : Fin r → I → ℤ) (b : Fin r → Fˣ) (α : I → ℤ)
    (D : ℤ) (c : Fin r → ℤ) (hc : ∀ j, ∑ i, w j i * α i = D * c j) :
    eval α (fun i => ∏ j, b j ^ w j i) = ∏ j, b j ^ (D * c j) := by
  unfold eval
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← hc]
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

end Dual

omit [CharZero F] in
private lemma abs_small_coeff (hp : 5 < p) {c : ℤ} (hc : c ≠ 0) (hb : c.natAbs ≤ 6) :
    A (c : F) = 1 := by
  have hn : p ≠ 6 := fun h => (by decide : ¬Nat.Prime 6) (h ▸ residueChar_prime F)
  have hc' : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hu : A (c.natAbs : F) = 1 := abs_nat_unit (Nat.not_dvd_of_pos_of_lt hc' (by omega))
  rcases c.natAbs_eq with e | e <;> rw [e] <;> simpa using hu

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

private lemma arc_factor (D : ℤ) (j : ℕ) :
    ∃ b : ℕ → Fˣ, Tendsto b atTop (𝓝 1) ∧
      ∀ᶠ k : ℕ in atTop, (b k : F) = 1 + ((p : F) ^ k) ^ (j + 1) / (D : F) := by
  classical
  let y (k : ℕ) := 1 + ((p : F) ^ k) ^ (j + 1) / (D : F)
  have ht : Tendsto (fun k : ℕ => (p : F) ^ k) atTop (𝓝 0) := by
    apply tendsto_abs_iff.mpr
    simp only [sub_zero, map_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one abs_prime_pos.le abs_prime_lt
  have hy : Tendsto y atTop (𝓝 1) := by
    have h := ((ht.pow (j + 1)).div_const (D : F)).const_add 1
    simpa [y] using h
  let b (k : ℕ) : Fˣ := if hn : y k ≠ 0 then Units.mk0 (y k) hn else 1
  have hb : ∀ᶠ k in atTop, (b k : F) = y k := by
    filter_upwards [hy.eventually (abs_locally one_ne_zero)] with k hk
    have hn : y k ≠ 0 := fun h => by simp [h] at hk
    simp [b, hn]
  refine ⟨b, Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr ?_, hb⟩
  exact hy.congr' (hb.mono fun _ h => h.symm)

/-- The factor from the integer exponent cancels the absolute value of the denominator. -/
private lemma arc_factor_norm {D c : ℤ} {j : ℕ} {b : ℕ → Fˣ} (hD : D ≠ 0)
    (ht : Tendsto b atTop (𝓝 1))
    (hb : ∀ᶠ k : ℕ in atTop, (b k : F) = 1 + ((p : F) ^ k) ^ (j + 1) / (D : F))
    (hc : A (c : F) = 1) :
    ∀ᶠ k : ℕ in atTop, A (((b k ^ (D * c) : Fˣ) : F) - 1) = (A (p : F) ^ k) ^ (j + 1) := by
  have ht' : Tendsto (fun k => (b k : F)) atTop (𝓝 1) := (Units.continuous_val.tendsto 1).comp ht
  filter_upwards [ht'.eventually (abs_zpow_near_one (D * c)), hb] with k hk he
  rw [Units.val_zpow_eq_zpow_val, hk, he, add_sub_cancel_left, Int.cast_mul,
    map_mul, hc, mul_one, map_div₀, map_pow, map_pow,
    mul_div_cancel₀ _ ((A).pos (Int.cast_ne_zero.mpr hD)).ne']

section Dominance
omit [CharZero F]

private lemma abs_of_close {y : F} (h : A (y - 1) < 1) : A y = 1 := by
  have hna : IsNonarchimedean A := residueNormalizedAbsoluteValue_add_le_max F
  have h' : A (y - 1) < A 1 := by rwa [map_one]
  simpa using hna.add_eq_left_of_lt (A).map_neg h'

omit [Fintype I] in
private lemma abs_product_lt {T : ℝ} (hp : 0 < T) (ht : T < 1) (f : I → F)
    (s : Finset I) (h : ∀ i ∈ s, A (f i - 1) < T) : A ((∏ i ∈ s, f i) - 1) < T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have hx := h i (Finset.mem_insert_self i s)
    have hy := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, show ∀ y : F, f i * y - 1 = f i * (y - 1) + (f i - 1)
      from fun y => by ring]
    refine (residueNormalizedAbsoluteValue_add_le_max F _ _).trans_lt (max_lt ?_ hx)
    rw [map_mul, abs_of_close (hx.trans ht), one_mul]
    exact hy

private lemma abs_product_lead {T : ℝ} (hp : 0 < T) (ht : T < 1) (f : I → F) (j : I)
    (hj : A (f j - 1) = T) (h : ∀ i, i ≠ j → A (f i - 1) < T) : A ((∏ i, f i) - 1) = T := by
  classical
  let y := ∏ i ∈ Finset.univ.erase j, f i
  have hy : A (y - 1) < T := abs_product_lt hp ht f _ fun i hi => h i (Finset.mem_erase.mp hi).1
  have hna : IsNonarchimedean A := residueNormalizedAbsoluteValue_add_le_max F
  have hlt : A (f j * (y - 1)) < A (f j - 1) := by
    rw [map_mul, abs_of_close (hj.trans_lt ht), one_mul, hj]
    exact hy
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ j)]
  change A (y * f j - 1) = T
  rw [show y * f j - 1 = (f j - 1) + f j * (y - 1) from by ring,
    hna.add_eq_left_of_lt (A).map_neg hlt, hj]

end Dominance

/-- The least index with nonzero coefficient gives the unique largest distance. -/
private lemma root_distance {r : ℕ} {c : Fin r → ℤ} (hp : 5 < p) (hc : c ≠ 0)
    (hcb : ∀ j, (c j).natAbs ≤ 6) {D : ℤ} (hD : D ≠ 0) {b : Fin r → ℕ → Fˣ}
    (hb : ∀ j, Tendsto (b j) atTop (𝓝 1) ∧ ∀ᶠ k : ℕ in atTop,
      (b j k : F) = 1 + ((p : F) ^ k) ^ (j.val + 1) / (D : F)) :
    ∃ n : ℕ, ∀ᶠ k : ℕ in atTop,
      A (((∏ j, b j k ^ (D * c j) : Fˣ) : F) - 1) = (A (p : F) ^ k) ^ n := by
  classical
  let s := Finset.univ.filter fun j => c j ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image id hs
  have hall : ∀ᶠ k : ℕ in atTop, ∀ j, c j ≠ 0 →
      A (((b j k ^ (D * c j) : Fˣ) : F) - 1) = (A (p : F) ^ k) ^ (j.val + 1) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : c j = 0
    · simp [hj]
    filter_upwards [arc_factor_norm hD (hb j).1 (hb j).2 (abs_small_coeff hp hj (hcb j))]
      with k hk _ using hk
  refine ⟨i.val + 1, ?_⟩
  filter_upwards [hall, eventually_gt_atTop 0] with k hk hk0
  have ht : 0 < A (p : F) ^ k := pow_pos abs_prime_pos _
  have ht' : A (p : F) ^ k < 1 := pow_lt_one₀ abs_prime_pos.le abs_prime_lt hk0.ne'
  rw [Units.coe_prod]
  refine abs_product_lead (pow_pos ht _) (pow_lt_one₀ ht.le ht' (Nat.succ_ne_zero _)) _ i
    (hk i (Finset.mem_filter.mp hi).2) ?_
  intro j hji
  by_cases hj : c j = 0
  · simpa [hj] using pow_pos ht (i.val + 1)
  have hij : i < j := lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    (Ne.symm hji)
  rw [hk j hj]
  exact pow_lt_pow_right_of_lt_one₀ ht ht' (Nat.succ_lt_succ hij)

private lemma arc_log {a : ℕ → Torus F I} (ha : Tendsto a atTop (𝓝 1)) (hp : 5 < p)
    (α : I → ℤ) (n : ℕ) (hn : ∀ᶠ k : ℕ in atTop,
      A ((eval α (a k) : F) - 1) = (A (p : F) ^ k) ^ n) :
    ∃ s : ℝ, ∀ᶠ k : ℕ in atTop, eval α (a k) ≠ 1 ∧ rootLog α (a k) = s * k := by
  have ht : Tendsto (fun k => (eval α (a k) : F)) atTop (𝓝 1) :=
    (Units.continuous_val.tendsto 1).comp ((tendsto_eval α).comp ha)
  have h2 : A (2 : F) = 1 := by
    simpa using abs_nat_unit (F := F) (m := 2) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  refine ⟨n * Real.log (A (p : F)), ?_⟩
  filter_upwards [ht.eventually abs_symmetric, hn] with k hk he
  constructor
  · intro h1
    have hpos := pow_pos (pow_pos (abs_prime_pos (F := F)) k) n
    rw [h1, Units.val_one, sub_self, map_zero] at he
    exact hpos.ne he
  · unfold rootLog
    rw [hk, h2, one_mul, he, Real.log_pow, Real.log_pow]
    ring

/-- A single arc with zero intercept for all the prescribed logarithms. -/
theorem rootArc : RootArcStatement.{u} := by
  intro K _ _ _ _ _ J _ S hp hS
  obtain ⟨r, Δ, hΔ, hS⟩ := hS
  obtain ⟨D, w, hD, hw⟩ := integral_dual hΔ
  choose b hb using fun j : Fin r => arc_factor (F := K) D j.val
  let a (k : ℕ) : Torus K J := fun i => ∏ j, b j k ^ w j i
  have ha : Tendsto a atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [a] using tendsto_finsetProd Finset.univ (fun j _ => (hb j).1.zpow (w j i))
  have hlog : ∀ α ∈ S, ∃ s : ℝ, ∀ᶠ k : ℕ in atTop,
      eval α (a k) ≠ 1 ∧ rootLog α (a k) = s * k := by
    intro α hα
    obtain ⟨c, hc, hcb, he⟩ := hS α hα
    obtain ⟨n, hn⟩ := root_distance hp hc hcb hD hb
    apply arc_log ha hp α n
    filter_upwards [hn] with k hk
    dsimp only [a]
    rw [eval_dual w (fun j => b j k) α D c (hw α c he)]
    exact hk
  choose! s hs using hlog
  exact ⟨a, s, ha, (eventually_all_finite S.finite_toSet).mpr hs⟩

omit [CharZero F] in
private lemma positive_restriction {S : Finset (I → ℤ)} (a : ℕ → Torus F I)
    (s : (I → ℤ) → ℝ) (h : ∀ᶠ k in atTop, ∀ α ∈ S, rootLog α (a k) = s α * k)
    {v} (hv : v ∈ positiveSpan F S) :
    ∃ P : ℂ[X], P.eval 0 = 0 ∧ ∀ᶠ k : ℕ in atTop, v (a k) = P.eval (k : ℂ) := by
  refine restrict_span _ a 0 ?_ hv
  rintro _ ⟨n, hn, α, hα, rfl⟩
  obtain ⟨P, hP, he⟩ := restrict_product a (fun _ => 0) s (by simpa using h) hα
  exact ⟨P, by simpa [hn.ne'] using hP, he⟩

/-- Restriction to the arc separates the whole positive span from nonzero constants. -/
theorem constantSeparation : ConstantSeparationStatement.{u} := by
  intro K _ _ _ _ _ J _ S hp hS c v hv he
  obtain ⟨a, s, ha, hs⟩ := rootArc K J S hp hS
  obtain ⟨P, hP, hpoly⟩ := positive_restriction a s
    (hs.mono fun _ hk α hα => (hk α hα).2) hv
  have h0 : (Polynomial.C c - P).eval 0 = 0 := by
    apply zero_of_poly_limit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually he, hs, hpoly] with k hk hk' hk''
    have hc : c = v (a k) := hk (fun α hα => (hk' α hα).1)
    simp [← hk'', hc]
  simpa [hP] using h0

/-- Radial uniqueness, existence of a root arc and separation of constants. -/
theorem logGermRigidity : LogGermRigidityStatement.{u} :=
  ⟨radialUniqueness, rootArc, constantSeparation⟩

end Langlands.Endoscopy.Weighted.LogGerm
