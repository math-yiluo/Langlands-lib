import Langlands.Endoscopy.Parameter.ConjugateDuality
import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.Representation.CyclicRestriction

/-! # Schur's lemma for conjugate pairings and uniqueness of parity -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix Langlands.FiniteRepresentation
universe u
variable {G : Type u} [Group G] {D : ConjugationData G} {m n : ℕ}
    {ρ : G →* ComplexGL m} {σ : G →* ComplexGL n} {ε δ : ℂ}
    {B C : LinearMap.BilinForm ℂ (Fin m → ℂ)}

namespace IsInvariantPairing
variable (hB : IsInvariantPairing D ρ B)
    (hC : ∀ g x y, C ((ρ (D.c g)).val *ᵥ x) ((ρ g).val *ᵥ y) = C x y)

/-- Express an invariant form through the second slot of a nondegenerate invariant form. -/
def comparison : (matrixObject ρ).representation.IntertwiningMap (matrixObject ρ).representation := by
  let e := LinearMap.BilinForm.toDual _ hB.1.flip
  let f := e.symm.toLinearMap.comp C.flip
  have hf (x y) : B x (f y) = C x y := LinearMap.congr_fun (e.apply_symm_apply (C.flip y)) x
  refine ⟨f, fun g => ?_⟩
  apply LinearMap.ext
  intro y
  change Fin m → ℂ at y
  change f ((ρ g).val *ᵥ y) = (ρ g).val *ᵥ f y
  apply e.injective
  apply LinearMap.ext
  intro x
  change B x _ = B x _
  let z := ((ρ (D.c g))⁻¹).val *ᵥ x
  have hz : (ρ (D.c g)).val *ᵥ z = x := by
    unfold z
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  rw [← hz, hf, hC, hB.2, hf]

include hB hC in
theorem proportional (hi : (matrixObject ρ).IsIrreducible) :
    ∃ a : ℂ, ∀ x y, C x y = a * B x y := by
  obtain ⟨a, ha⟩ := CyclicRestriction.end_eq_smul_one _ hi (hB.comparison hC)
  refine ⟨a, fun x y => ?_⟩
  let e := LinearMap.BilinForm.toDual _ hB.1.flip
  have hy : e.symm (C.flip y) = a • y := LinearMap.congr_fun ha y
  have hh := LinearMap.congr_fun (e.apply_symm_apply (C.flip y)) x
  rw [hy, map_smul, LinearMap.smul_apply] at hh
  exact hh.symm

end IsInvariantPairing

theorem HasParity.unique (hi : (matrixObject ρ).IsIrreducible)
    (hε : HasParity D ρ ε) (hδ : HasParity D ρ δ) : ε = δ := by
  obtain ⟨_, B, hB, hε⟩ := hε
  obtain ⟨_, C, hC, hδ⟩ := hδ
  obtain ⟨a,ha⟩ := hB.proportional hC.2 hi
  have hn : Nontrivial (Fin m → ℂ) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (matrixObject ρ).representation.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : Fin m → ℂ)
  obtain ⟨y,hy⟩ := not_forall.mp (mt (hC.1.1 x) hx)
  have hy' : C y ((ρ D.d).val *ᵥ x) ≠ 0 := right_ne_zero_of_mul (show δ * C y ((ρ D.d).val *ᵥ x) ≠ 0 by rwa [← hδ])
  apply mul_right_cancel₀ hy'
  rw [← hδ, ha, ha, hε x y, mul_left_comm]

theorem HasParity.pull (e : FiniteRepresentation.Equiv (matrixObject ρ) (matrixObject σ))
    (h : HasParity D σ ε) : HasParity D ρ ε := by
  obtain ⟨hs, B, hB, h⟩ := h
  let f : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := e.toLinearEquiv
  have hf (g : G) (x : Fin m → ℂ) : f ((ρ g).val *ᵥ x) = (σ g).val *ᵥ f x :=
    Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  refine ⟨hs, LinearMap.BilinForm.congr f.symm B,
    ⟨(LinearMap.BilinForm.nondegenerate_congr_iff f.symm).mpr hB.1, ?_⟩, ?_⟩
  · intro g x y
    change B (f _) (f _) = B (f x) (f y)
    rw [hf,hf,hB.2]
  · intro x y
    change B (f x) (f y) = ε * B (f y) (f _)
    rw [hf, h]

end Langlands.Endoscopy.Parameter
