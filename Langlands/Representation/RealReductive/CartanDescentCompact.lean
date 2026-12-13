import Langlands.Representation.RealReductive.CartanDescentPolar
import Langlands.Representation.RealReductive.CartanLogarithmBound
import Langlands.Representation.RealReductive.CartanSemisimpleOrbit

/-! # Compact bounds for descent near a normal element -/

noncomputable section

set_option autoImplicit false

open Filter Topology Set Module Polynomial Langlands.LinearLieGroup
open scoped Pointwise

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {s : R.zeroGroup}

abbrev descentVal (x : R.zeroGroup) : A := (R.zeroGroupToUnits x : A)

theorem continuous_descentVal : Continuous R.descentVal :=
  Units.continuous_val.comp R.isClosedEmbedding_zeroGroupToUnits.continuous

def descentConj (x : R.zeroGroup) : A ≃ₐ[ℝ] A :=
  MulSemiringAction.toAlgEquiv ℝ A (ConjAct.toConjAct (R.zeroGroupToUnits x)⁻¹)

theorem descentConj_val (x y : R.zeroGroup) :
    R.descentConj x (R.descentVal y) = R.descentVal (x⁻¹ * y * x) := by
  unfold descentVal
  rw [map_mul, map_mul, map_inv]
  rfl

private theorem compact_descent_fiber (s : R.zeroGroup) {K : Set A} (hK : IsCompact K) :
    IsCompact (R.descentVal ⁻¹' (K ∩ {y | Algebra.norm ℝ y = Algebra.norm ℝ (R.descentVal s)})) := by
  let C := K ∩ {y | Algebra.norm ℝ y = Algebra.norm ℝ (R.descentVal s)}
  have hC : IsCompact C := hK.inter_right (isClosed_eq continuous_descent_norm continuous_const)
  have hCu : C ⊆ Set.range (Units.val : Aˣ → A) := by
    intro y hy
    have hu := (R.zeroGroupToUnits s).isUnit.map (Algebra.norm ℝ)
    exact isUnit_of_descent_norm_ne_zero (show Algebra.norm ℝ y ≠ 0 by rw [hy.2]; exact hu.ne_zero)
  have hU : IsCompact (Units.val ⁻¹' C : Set Aˣ) :=
    (Units.isOpenEmbedding_val.isEmbedding.isCompact_iff).mpr
      (by rwa [Set.image_preimage_eq_of_subset hCu])
  exact R.isClosedEmbedding_zeroGroupToUnits.isCompact_preimage hU

private theorem compact_base_conjugators
    (hs : (Algebra.lmul ℝ A (R.descentVal s)).IsSemisimple)
    {K : Set R.zeroGroup} (hK : IsCompact K) :
    ∃ B : Set R.zeroGroup, IsCompact B ∧ ∀ x : R.zeroGroup, x⁻¹ * s * x ∈ K →
      ∃ b ∈ B, x⁻¹ * s * x = b⁻¹ * s * b := by
  let p := minpoly ℝ (Algebra.lmul ℝ A (R.descentVal s))
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree
  have hy : aeval (R.descentVal s) p = 0 := by
    apply Algebra.lmul_injective (R := ℝ)
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval ℝ _
  let e := R.zeroGroupUnitsEquiv
  obtain ⟨B,hB,h⟩ := compact_semisimple_conjugators R.isExpLieAlgebra_zeroGroupUnits
    (e s) hp hy (hK.image e.continuous)
  refine ⟨e.symm '' B, hB.image e.symm.continuous, fun x hx => ?_⟩
  obtain ⟨b,hb,he⟩ := h (e x) (by rw [← map_inv, ← map_mul, ← map_mul]; exact mem_image_of_mem e hx)
  refine ⟨e.symm b, mem_image_of_mem _ hb, e.injective ?_⟩
  simpa only [map_mul, map_inv, e.apply_symm_apply] using he

/-- Uniform compact representatives modulo the connected centralizer. -/
theorem compact_descent_conjugators (ha : Commute (R.descentVal s) (R.dagger (R.descentVal s)))
    {K : Set R.zeroGroup} (hK : IsCompact K) :
    ∃ B : Set R.zeroGroup, IsCompact B ∧ ∀ᶠ y in 𝓝 s, Commute s y →
      ∀ x : R.zeroGroup, x⁻¹ * y * x ∈ K → ∃ b ∈ B, x * b⁻¹ ∈ R.cartanDescentGroup s := by
  have hs := R.isSemisimple_lmul_of_normal ha
  obtain ⟨C,hC,h⟩ := exists_compact_semisimple_conjugates _ hs (hK.image R.continuous_descentVal)
  obtain ⟨B,hB,hb⟩ := R.compact_base_conjugators hs (R.compact_descent_fiber s hC)
  let D : Set R.zeroGroup := Subtype.val ⁻¹' (R.maximalCompact : Set G)
  have hD : IsCompact D := R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
    R.isCompact_maximalCompact
  refine ⟨D * B, hD.mul hB, ?_⟩
  filter_upwards [(R.continuous_descentVal.tendsto s).eventually h] with y hy
  intro hsy x hx
  have hc : Commute (R.descentVal s) (R.descentVal y) := by
    have he := congrArg R.descentVal hsy.eq
    simp only [descentVal, map_mul, Units.val_mul] at he
    exact he
  have ht := hy hc (R.descentConj x) (by rw [R.descentConj_val]; exact mem_image_of_mem _ hx)
  obtain ⟨b,hb',he⟩ := hb x (by
    rw [Set.mem_preimage]
    rw [← R.descentConj_val]
    exact ⟨ht, descent_norm_equiv _ _⟩)
  have hz : Commute s (x * b⁻¹) := by
    calc
      s * (x * b⁻¹) = x * (x⁻¹ * s * x) * b⁻¹ := by group
      _ = x * b⁻¹ * s := by rw [he]; group
  obtain ⟨k,hk,hz'⟩ := R.polar_descent ha hz
  exact ⟨k * b, mul_mem_mul hk hb', by rw [mul_inv_rev, ← mul_assoc]; exact hz'⟩

/-- A compact bound for conjugated logarithms in the centralizer. -/
theorem compact_descent_log (s : R.zeroGroup) {K : Set R.zeroGroup} (hK : IsCompact K) :
    ∃ D : Set A, IsCompact D ∧ ∀ᶠ X in 𝓝 (0 : A), ∀ l : R.cartanDescentGroup s,
      ∀ y : R.zeroGroup, R.descentVal y = NormedSpace.exp X →
        (l : R.zeroGroup)⁻¹ * (s * y) * l ∈ K → R.descentConj l X ∈ D := by
  obtain ⟨B,hB⟩ := exists_bound_log_conjugates (hK.image (R.continuous_descentVal.comp
    (continuous_const.mul continuous_id : Continuous (fun x : R.zeroGroup => s⁻¹ * x))))
  refine ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, ?_⟩
  filter_upwards [hB] with X hX
  intro l y hy hl
  rw [Metric.mem_closedBall, dist_zero_right]
  apply hX (R.descentConj l)
  rw [← hy, R.descentConj_val]
  refine ⟨_, hl, ?_⟩
  change R.descentVal (s⁻¹ * ((l : R.zeroGroup)⁻¹ * (s * y) * l)) = _
  rw [← mul_assoc (l : R.zeroGroup)⁻¹ s, (R.descent_commute l.2).inv_right.eq.symm]
  congr 1
  group

end Langlands.RealReductive.RealReductiveGroup
