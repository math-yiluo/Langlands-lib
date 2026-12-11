import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Criteria for the triviality of the modular character -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

namespace Langlands.ModularCharacter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

/-- For a Haar measure `μ`, right translation by `g` multiplies `μ` by the modular character. -/
theorem map_mul_right_eq_smul [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] (g : G) : Measure.map (· * g) μ = modularCharacter g • μ := by
  change _ = modularCharacterFun g • μ
  rw [modularCharacterFun_eq_haarScalarFactor μ g]
  exact isMulLeftInvariant_eq_smul _ μ

/-- The modular character is invariant under topological group automorphisms. -/
theorem modularCharacter_map (α : G ≃ₜ* G) (g : G) :
    modularCharacter (α g) = modularCharacter g := by
  borelize G
  let μ : Measure G := haar
  let ν : Measure G := Measure.map α μ
  have : IsHaarMeasure ν := α.isHaarMeasure_map μ
  have hα : Measurable α := α.continuous.measurable
  have h1 : Measure.map (· * α g) ν = Measure.map α (Measure.map (· * g) μ) := by
    rw [Measure.map_map (measurable_mul_const (α g)) hα,
      Measure.map_map hα (measurable_mul_const g)]
    congr 1
    funext x
    simp only [Function.comp_apply, map_mul]
  rw [map_mul_right_eq_smul μ g, Measure.map_smul, map_mul_right_eq_smul ν (α g)] at h1
  swap
  · exact hα.aemeasurable
  have K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have hK := congrArg (fun m : Measure G => m (K : Set G)) h1
  change modularCharacter (α g) • ν K = modularCharacter g • ν K at hK
  have hpos : ν K ≠ 0 := (measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
  have hfin : ν K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  exact ENNReal.coe_inj.mp ((ENNReal.mul_left_inj hpos hfin).mp hK)

/-- An element fixed by an anti-automorphism has trivial modular character. -/
theorem modularCharacter_eq_one_of_anti (τ : G ≃ₜ G) (hτ : ∀ x y, τ (x * y) = τ y * τ x)
    {g : G} (hg : τ g = g) : modularCharacter g = 1 := by
  have hinv (x : G) : τ x⁻¹ = (τ x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hτ, mul_inv_cancel]
    have h1 := hτ 1 1
    rw [mul_one] at h1
    calc τ 1 = τ 1 * τ 1 * (τ 1)⁻¹ := by group
      _ = 1 := by rw [← h1, mul_inv_cancel]
  let α : G ≃ₜ* G :=
    { toFun := fun x => (τ x)⁻¹
      invFun := fun y => τ.symm y⁻¹
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_mul' := fun x y => by simp only [hτ, mul_inv_rev]
      continuous_toFun := τ.continuous.inv
      continuous_invFun := τ.symm.continuous.comp continuous_inv }
  have h := modularCharacter_map α g
  change modularCharacter (τ g)⁻¹ = _ at h
  rw [hg, map_inv] at h
  have hpos : 0 < modularCharacter g := modularCharacterFun_pos g
  have hsq : modularCharacter g * modularCharacter g = 1 := by
    nth_rewrite 1 [← h]
    exact inv_mul_cancel₀ hpos.ne'
  exact (pow_eq_one_iff_of_nonneg hpos.le two_ne_zero).mp (by rw [sq]; exact hsq)

/-- A trivial modular character makes every Haar measure right invariant. -/
theorem isMulRightInvariant_of_modularCharacter_eq_one [MeasurableSpace G] [BorelSpace G]
    (h : ∀ g : G, modularCharacter g = 1) (μ : Measure G) [IsHaarMeasure μ] :
    IsMulRightInvariant μ :=
  ⟨fun g => by rw [map_mul_right_eq_smul μ g, h g, one_smul]⟩

end Langlands.ModularCharacter
