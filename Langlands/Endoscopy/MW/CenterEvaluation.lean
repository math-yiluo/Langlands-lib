import Langlands.Endoscopy.Weighted.LeviCenterProduct

/-! # Evaluation on simple roots of the dual group omitted by a Levi -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Weighted Multiplicative

variable (H : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ]

/-- A standard Levi in a based root datum with a group action preserving the pair. -/
structure StandardLevi where
  ρ : Γ →* basedAutomorphisms H.datum H.base
  J : Set H.I
  subset : J ⊆ H.simple
  stable : ∀ γ i, i ∈ J ↔ (ρ γ).val.indexEquiv i ∈ J

namespace StandardLevi
variable {H Γ} (M : StandardLevi H Γ)

/-- The full dual Levi center in the ambient torus. -/
def center : Subgroup (DualTorus H) where
  carrier := {z | ∀ i ∈ M.J, z (ofAdd (H.datum.coroot i)) = 1}
  one_mem' _ _ := rfl
  mul_mem' h k i hi := by rw [MonoidHom.mul_apply, h i hi, k i hi, one_mul]
  inv_mem' h i hi := by rw [MonoidHom.inv_apply, h i hi, inv_one]

abbrev fixed := standardFixedCenter H M.ρ M.J

/-- The orbit relation on the omitted simple roots of the dual group. -/
def orbitRel : Setoid ↥(H.simple \ M.J) where
  r i j := ∃ γ, (M.ρ γ).val.indexEquiv i = j.val
  iseqv := by
    constructor
    · exact fun i => ⟨1, by rw [map_one]; rfl⟩
    · rintro i j ⟨γ, hγ⟩
      refine ⟨γ⁻¹, ?_⟩
      rw [map_inv, ← hγ]
      exact Equiv.symm_apply_apply _ _
    · rintro i j k ⟨γ, hγ⟩ ⟨δ, hδ⟩
      refine ⟨δ * γ, ?_⟩
      rw [map_mul, ← hδ, ← hγ]
      rfl

abbrev Orbits := Quotient M.orbitRel

/-- Evaluation at orbit representatives. -/
def eval : M.fixed →* (M.Orbits → ℂˣ) where
  toFun z o := z.val (ofAdd (H.datum.coroot o.out.val))
  map_one' := rfl
  map_mul' _ _ := rfl

end StandardLevi

/-- Simple root coordinates for the fixed dual Levi center modulo the fixed
ambient center, and the descent criterion for a central translate. -/
def CenterEvaluationStatement : Prop :=
  ∀ (H : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ] (M : StandardLevi H Γ),
    (∀ b : H.I → ℂˣ, (∀ γ i, i ∈ H.simple → b ((M.ρ γ).val.indexEquiv i) = b i) →
      (∀ i ∈ M.J, b i = 1) →
      ∃ z ∈ M.fixed, ∀ i ∈ H.simple, z (ofAdd (H.datum.coroot i)) = b i) ∧
    (∀ (z : M.fixed) (i : ↥(H.simple \ M.J)),
      M.eval z (Quotient.mk M.orbitRel i) = z.val (ofAdd (H.datum.coroot i))) ∧
    Function.Surjective M.eval ∧
    M.eval.ker = (LocalDuality.pinnedFixedCentre H M.ρ).comap M.fixed.subtype ∧
    ∀ z ∈ M.center, (∀ γ, z / dualAction H (M.ρ γ).val z ∈ dualCentre H) ↔
      ∃ u ∈ M.fixed, z / u ∈ dualCentre H

end Langlands.Endoscopy.MW
