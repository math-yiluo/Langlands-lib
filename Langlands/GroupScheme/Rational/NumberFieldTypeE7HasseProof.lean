import Langlands.GroupScheme.GaloisCocycleScalarExtension
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6HasseReduction
import Langlands.GroupScheme.Rational.NumberFieldTypeE7QuadraticHasse
import Langlands.GroupScheme.Rational.NumberFieldTypeE7QuadraticSplittingFieldProof
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.Reductive.TitsIndexSeparableScalarExtension

/-! # The number-field Hasse kernel for simply connected groups of type `E_7` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false in
/-- The `E_7` Hasse kernel follows from vanishing over totally complex fields for quasi-split
`E_7`, the existence of totally complex quadratic extensions making `G` quasi-split, and the
Hasse kernel on such quadratic covers. -/
theorem numberFieldTypeE7Hasse_of_inputs
    (hTC : NumberFieldTotallyComplexTypeE7Statement.{u})
    (hB : NumberFieldTypeE7QuadraticSplittingFieldStatement.{u})
    (hC : NumberFieldTypeE7QuadraticHasseStatement.{u}) :
    NumberFieldTypeE7HasseStatement.{u} := by
  intro F _ _ G _ _ d e hsc habs hE7 L _ _ _ _ ξ hξ
  obtain ⟨E, hE2, hEc, hqs⟩ := hB F G d e hsc habs hE7
  have : Algebra.IsQuadraticExtension F E := ⟨hE2⟩
  have : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hE2
  have : NumberField E := NumberField.of_module_finite F E
  have : Algebra.IsSeparable F E :=
    Algebra.isSeparable_tower_bot_of_isSeparable F E (SeparableClosure F)
  have : IsGalois F E := inferInstance
  obtain ⟨M, φL, φE, hMfin, hMgal⟩ := TypeE6HasseReduction.exists_common_galois F L E
  let : Algebra L M := φL.toRingHom.toAlgebra
  let : Algebra E M := φE.toRingHom.toAlgebra
  let : Module E M := Algebra.toModule
  let : Module L M := Algebra.toModule
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq (fun x => (φL.commutes x).symm)
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq (fun x => (φE.commutes x).symm)
  have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite F E M
  have : IsGalois E M := IsGalois.tower_top_of_isGalois F E M
  have hEtriv : (ξ.baseChangePullback (Spec.algebraMap F E)).IsTrivial := by
    let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
    let X := d.separableScalarExtension E (TypeE6HasseReduction.closureEquiv F E)
    let GE := (GroupScheme.baseChange (algebraBaseMap F E)).obj G
    have : IsAffineHom GE.X.hom := by
      change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom _)
      infer_instance
    have : LocallyOfFiniteType GE.X.hom := by
      change LocallyOfFiniteType (CategoryTheory.Limits.pullback.snd G.X.hom _)
      infer_instance
    have hscE : IsSimplyConnected GE := (isSimplyConnected_fieldExtension_iff G).mpr hsc
    have habsE : IsAbsolutelyAlmostSimple GE := habs.baseChange_of_algebraicExtension
    let eE := X.vertices.symm.trans e
    have hE7E : ∀ a b, X.index.cartan a b = CartanMatrix.E 7 (eE a) (eE b) := by
      intro a b
      have h := X.cartan_eq (X.vertices.symm a) (X.vertices.symm b)
      simp only [Equiv.apply_symm_apply] at h
      rw [h]
      exact hE7 _ _
    exact GaloisCocycle.isTrivial_baseChange_of_scalarExtension (K := E) (M := M) ξ
      (hTC E GE X.index eE hscE habsE hE7E hqs M _)
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact Cocycle.isTrivial_of_baseChange_isTrivial_of_kernel M ξ hξ hEtriv
    (hC F G d e hsc habs hE7 E hE2 hqs)

/-- A cocycle of a simply connected group of type `E_7` over a number field is trivial
if it is trivial on the full pullback of its finite Galois cover at every place. -/
theorem numberFieldTypeE7Hasse : NumberFieldTypeE7HasseStatement.{u} :=
  numberFieldTypeE7Hasse_of_inputs numberFieldTotallyComplexTypeE7
    numberFieldTypeE7QuadraticSplittingField numberFieldTypeE7QuadraticHasse

end Langlands.GroupScheme
