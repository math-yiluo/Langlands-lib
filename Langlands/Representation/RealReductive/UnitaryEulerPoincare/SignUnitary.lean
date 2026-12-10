import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignGroup
import Langlands.Shimura.Unitary.HarrisUnitaryHighestWeightEquivalence

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.LinearLieGroup
open Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

variable {m : ℕ}

/-- The character of an irreducible finite-dimensional representation of `U(p, q)` whose
differential has highest weight `κ` is the restriction of the character of the holomorphic
model of highest weight `κ`. -/
theorem trace_eq_modelHom_unitary {p : ℕ} (σ : AlgebraInvolution ℝ (MatrixAlgebra (m + 1)))
    (hσ : ∀ X : MatrixAlgebra (m + 1),
      σ X () = signatureMatrix (m + 1) p * star (X ()) * signatureMatrix (m + 1) p)
    (κ : Fin (m + 1) → ℤ) {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ξK : Representation ℂ σ.unitary W)
    (ξ : HarrisUnitaryLieAlgebra (m + 1) Unit →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hirr : IsIrreducibleLieRepresentation ξ) (hhw : IsHarrisUnitaryHighestWeight ξ fun _ => κ)
    (hdiff : IsUnitaryDifferential σ ξK ξ) (γ : σ.unitary) :
    LinearMap.trace ℂ W (ξK γ) = Matrix.trace (modelHom κ (γ : ComplexGroup (m + 1))).val := by
  have hκ := antitone_of_isHarrisUnitaryHighestWeight ξ κ hhw
  obtain ⟨hirrM, hhwM⟩ := modelLie_irreducible_highestWeight κ hκ
  obtain ⟨e, he⟩ := exists_equiv_of_harrisUnitaryHighestWeight ξ (modelLie κ) hirr hirrM
    (fun _ => κ) hhw hhwM
  obtain rfl := eq_productUnitaryInvolution σ hσ
  let h := isExpLieAlgebra_unitaryLie Unit (m + 1) fun _ => p
  let τ : Representation ℂ (productUnitaryInvolution Unit (m + 1) fun _ => p).unitary
      (Fin (modelDim κ) → ℂ) :=
    (matrixRep (modelHom κ)).comp (productUnitaryInvolution Unit (m + 1) fun _ => p).unitary.subtype
  have hτ : ∀ (X : unitaryLie Unit (m + 1) fun _ => p) (w : Fin (modelDim κ) → ℂ)
      (ℓ : (Fin (modelDim κ) → ℂ) →ₗ[ℂ] ℂ),
      HasDerivAt (fun t : ℝ => ℓ (τ (h.expG (t • X)) w))
        (ℓ (modelLie κ (HarrisUnitaryLieAlgebra.mk X) w)) 0 := by
    intro X w ℓ
    have hc := isUnitaryTangent_expG (n := m + 1) p X
    exact hasDerivAt_linear_mulVec
      (hasDerivAt_modelHom κ (γ := fun t : ℝ => (h.expG (t • X) : ComplexGroup (m + 1)))
        (congrArg Subtype.val hc.1) hc.2) w ℓ
  have key := intertwines_of_isExpLieAlgebra h (mem_connectedComponentOfOne_unitary p) ξK τ
    (fun X => ξ (HarrisUnitaryLieAlgebra.mk X))
    (fun X => modelLie κ (HarrisUnitaryLieAlgebra.mk X))
    (fun X w ℓ => hdiff _ _ (isUnitaryTangent_expG p X) w ℓ) hτ e.toLinearMap
    (fun X v => he _ v)
  have hconj : ξK γ =
      e.symm.conj (Matrix.toLin' (modelHom κ (γ : ComplexGroup (m + 1))).val) := by
    apply LinearMap.ext
    intro v
    have k := key γ v
    change e (ξK γ v) =
      Matrix.toLin' (modelHom κ (γ : ComplexGroup (m + 1))).val (e v) at k
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_symm]
    rw [← k, LinearEquiv.symm_apply_apply]
  rw [hconj, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

end Langlands.RealReductive.UnitaryEulerPoincare
