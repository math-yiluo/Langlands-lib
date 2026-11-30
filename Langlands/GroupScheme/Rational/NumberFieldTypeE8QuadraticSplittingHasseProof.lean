import Langlands.GroupScheme.Rational.NumberFieldHasseInflation
import Langlands.GroupScheme.Rational.NumberFieldQuadraticAnisotropicToralKernelProof
import Langlands.GroupScheme.Rational.NumberFieldQuadraticQuasiSplitToralReductionProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6HasseReduction
import Langlands.GroupScheme.Rational.NumberFieldTypeE8HasseReduction
import Langlands.LinearAlgebra.CartanENumbering

/-! # The real-place step of the Hasse principle in type `E_8` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- A permutation of the simple vertices preserving the Cartan pairings of an `E_8`
numbering is the identity. -/
private theorem cartan_perm_eq_refl_of_typeE8 {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8)
    (hE8 : ∀ a b, d.cartan a b = CartanMatrix.E 8 (e a) (e b))
    (π : d.Vertex ≃ d.Vertex) (hπ : ∀ a b, d.cartan (π a) (π b) = d.cartan a b) :
    π = Equiv.refl d.Vertex := by
  have hf := CartanENumbering.rigid_eight (fun i => e (π (e.symm i))) (fun i j => by
    rw [← hE8, hπ, hE8]
    simp only [Equiv.apply_symm_apply])
  refine Equiv.ext fun a => ?_
  have h := hf (e a)
  simp only [Equiv.symm_apply_apply] at h
  exact e.injective h

set_option backward.isDefEq.respectTransparency false in
/-- The real-place step of the Hasse principle in type `E_8`: toral reduction on the
quadratic cover and the anisotropic toral kernel, combined by inflation–restriction. -/
theorem numberFieldTypeE8QuadraticSplittingHasse :
    NumberFieldTypeE8QuadraticSplittingHasseStatement.{u} := by
  intro F _ _ G _ _ d e hsc _ hE8 L _ _ _ _ hqs hvanL M _ _ _ _ ξ hξ
  have hfin : Module.finrank F L = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F L
  have : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hfin
  have : IsGalois F L := inferInstance
  have hker : ∀ θ : Cocycle G (GaloisCocycle.cover F L), θ.LocallyTrivial → θ.IsTrivial := by
    intro θ hθ
    obtain ⟨T, i, η, hmax, hsplit, haniso, hη, hcoh⟩ :=
      numberFieldQuadraticQuasiSplitToralReduction F G d
        (cartan_perm_eq_refl_of_typeE8 d e hE8) L hfin hqs θ (fun w _ => hθ (.inl w))
    exact Cocycle.IsTrivial.of_cohomologous hcoh.symm
      (numberFieldQuadraticAnisotropicToralKernel F G hsc L hfin T i hmax hsplit haniso η hη)
  obtain ⟨N, φM, φL, hNfin, hNgal⟩ := TypeE6HasseReduction.exists_common_galois F M L
  let : Algebra M N := φM.toRingHom.toAlgebra
  let : Algebra L N := φL.toRingHom.toAlgebra
  let : Module M N := Algebra.toModule
  let : Module L N := Algebra.toModule
  have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq (fun x => (φM.commutes x).symm)
  have : IsScalarTower F L N := IsScalarTower.of_algebraMap_eq (fun x => (φL.commutes x).symm)
  have : FiniteDimensional L N := Module.Finite.of_restrictScalars_finite F L N
  have : IsGalois L N := IsGalois.tower_top_of_isGalois F L N
  have hE : (ξ.baseChangePullback (Spec.algebraMap F L)).IsTrivial :=
    GaloisCocycle.isTrivial_baseChange_of_scalarExtension (M := N) ξ (hvanL N _)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact Cocycle.isTrivial_of_baseChange_isTrivial_of_kernel N ξ hξ hE hker

end Langlands.GroupScheme
