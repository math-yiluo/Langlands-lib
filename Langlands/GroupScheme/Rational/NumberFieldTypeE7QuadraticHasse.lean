import Langlands.GroupScheme.Rational.NumberFieldTypeE7HasseInputs
import Langlands.GroupScheme.Rational.NumberFieldQuadraticQuasiSplitToralReductionProof
import Langlands.GroupScheme.Rational.NumberFieldQuadraticAnisotropicToralKernelProof
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation
import Langlands.LinearAlgebra.CartanE7Root

/-! # The quadratic Hasse kernel in type `E_7`

`numberFieldQuadraticQuasiSplitToralReduction` gives torus representatives of quadratic
cocycles. The Cartan rigidity of type `E_7` permits its use here. The vanishing of the
images of these representatives is `NumberFieldQuadraticAnisotropicToralKernelStatement`,
proved by `numberFieldQuadraticAnisotropicToralKernel`.
-/

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

/-- Toral vanishing for anisotropic maximal tori split by a quadratic extension implies
the quadratic Hasse kernel in type `E_7`. -/
theorem numberFieldTypeE7QuadraticHasse_of_anisotropicToralKernel
    (hani : NumberFieldQuadraticAnisotropicToralKernelStatement.{u}) :
    NumberFieldTypeE7QuadraticHasseStatement.{u} := by
  intro F _ _ G _ _ d e hsc _ hcart L _ _ hdegree hqs ξ hξ
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by rw [hdegree]; decide)
  have : Algebra.IsQuadraticExtension F L := ⟨hdegree⟩
  have : IsGalois F L := inferInstance
  have hrigid (π : Equiv.Perm d.Vertex)
      (hπ : ∀ a b, d.cartan (π a) (π b) = d.cartan a b) : π = Equiv.refl d.Vertex := by
    let τ : Equiv.Perm (Fin 7) := e.symm.trans (π.trans e)
    have hτ (a b : Fin 7) : CartanMatrix.E 7 (τ a) (τ b) = CartanMatrix.E 7 a b := by
      simp only [τ, Equiv.trans_apply]
      rw [← hcart, hπ, hcart, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply Equiv.ext
    intro a
    exact e.injective (by simpa [τ] using CartanE7Root.rigid τ hτ (e a))
  obtain ⟨T, i, η, hi, hsplit, haniso, hη, hcoh⟩ :=
    numberFieldQuadraticQuasiSplitToralReduction F G d hrigid L hdegree hqs ξ
      (fun w _ => hξ (.inl w))
  exact Cocycle.IsTrivial.of_cohomologous hcoh.symm
    (hani F G hsc L hdegree T i hi hsplit haniso η hη)

/-- A simply connected group of type `E_7` over a number field that becomes quasi-split
over a quadratic extension has trivial Hasse kernel on that quadratic cover. -/
theorem numberFieldTypeE7QuadraticHasse :
    NumberFieldTypeE7QuadraticHasseStatement.{u} :=
  numberFieldTypeE7QuadraticHasse_of_anisotropicToralKernel
    numberFieldQuadraticAnisotropicToralKernel

end Langlands.GroupScheme
