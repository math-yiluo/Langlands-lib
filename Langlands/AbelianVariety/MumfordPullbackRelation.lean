import Langlands.AlgebraicGeometry.Picard.MumfordRosatiEulerDegreeAssembly
import Langlands.AlgebraicGeometry.Picard.MumfordRosatiMixedEulerTraceReduction
import Langlands.AlgebraicGeometry.Picard.RosatiMultiplierPositivityReduction
import Langlands.AbelianVariety.PositiveFormSimilitude

/-! # Endomorphisms multiplying a polarizing line bundle class -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianVariety.MumfordPullbackRelation

open Langlands.AbelianScheme Langlands.AbelianScheme.Rosati
open Langlands.AbelianScheme.MumfordPicardClass
open Langlands.AbelianScheme.Rosati.MumfordTraceReduction
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (P : Prerequisites.{u}) (k : Type u) [Field k]
  (A : AbelianScheme (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
  (W : DualData A) (lam : A ⟶ W.dual P)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- If the polarization `lam` is the Mumford map of a presented line bundle `L` and the class
of `f^* L` is `n` times the class of `L`, then `f ≫ lam ≫ f^∨ = n • lam`. -/
theorem comp_comp_dualMap_eq_nsmul (L : LineBundle A.X.left)
    (B : LineBundle (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (evaluationB : tensorObj ((Scheme.Modules.pullback (unitSection A)).obj L.obj) B.obj ≅
      structureSheaf (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (M : LineBundle A.X.left)
    (evaluation : tensorObj (LineBundle.normalize P.preservation A.X.hom (unitSection A)
      (unitSection_comp A) L B evaluationB).obj.carrier M.obj ≅ structureSheaf A.X.left)
    (hlam : (groupHom lam).hom.hom =
      mumfordSchemeMapOfLineBundle P.preservation A L B evaluationB M evaluation
        P.square W.hasDual)
    (f : A ⟶ A) (n : ℕ)
    (hcl : ((LineBundle.pullback (hom f)).obj L).classOf = n • L.classOf) :
    (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P) = n • lam := by
  have hD : (groupHom (dualMap P W f)).hom.hom =
      dualSchemeMap homPicardZeroPullback f W.hasDual W.hasDual :=
    Over.OverMorphism.ext (dualAbelianSchemeMapFromEvaluation_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f)
  have hcomp : (groupHom (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P)).hom.hom =
      (groupHom f).hom.hom ≫ (groupHom lam).hom.hom ≫ (groupHom (dualMap P W f)).hom.hom :=
    rfl
  have heq : (groupHom (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P)).hom.hom =
      (groupHom (n • lam)).hom.hom := by
    apply pointClass_injective P A W
    rw [hom_nsmul_eq_pow, pointClass_pow, hcomp, hD, hlam,
      pointClass_comp_mumford_comp_dual, pointClass_mumfordSchemeMapOfLineBundle,
      classOf_mumfordFamily P k A, hcl]
    simp only [map_nsmul]
    have key : ∀ {G : Type (u + 1)} [AddCommGroup G] (a b c : G) (m : ℕ),
        m • a - m • b - m • c = m • (a - b - c) := by
      intros
      simp only [smul_sub]
    exact key _ _ _ n
  have hg : groupHom (f ≫ lam ≫ dualMap P W f : A ⟶ W.dual P) = groupHom (n • lam) := by
    ext1
    exact heq
  exact hg

/-- **The Rosati relation for a class-multiplying endomorphism.** Under the hypotheses of
`comp_comp_dualMap_eq_nsmul`, the Rosati involution of `lam` satisfies `f† f = n`. -/
theorem involution_mul_self_eq_natCast (hadd : W.Additivity P) [HasRationalInverse P W lam]
    (L : LineBundle A.X.left)
    (B : LineBundle (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (evaluationB : tensorObj ((Scheme.Modules.pullback (unitSection A)).obj L.obj) B.obj ≅
      structureSheaf (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (M : LineBundle A.X.left)
    (evaluation : tensorObj (LineBundle.normalize P.preservation A.X.hom (unitSection A)
      (unitSection_comp A) L B evaluationB).obj.carrier M.obj ≅ structureSheaf A.X.left)
    (hlam : (groupHom lam).hom.hom =
      mumfordSchemeMapOfLineBundle P.preservation A L B evaluationB M evaluation
        P.square W.hasDual)
    (f : A ⟶ A) (n : ℕ)
    (hcl : ((LineBundle.pullback (hom f)).obj L).classOf = n • L.classOf) :
    involution P W hadd lam (CategoryTheory.End.of (homToHom0 f)) *
        CategoryTheory.End.of (homToHom0 f) = algebraMap ℚ (End0 A) n := by
  have hint := comp_comp_dualMap_eq_nsmul P k A W lam L B evaluationB M evaluation hlam f n hcl
  rw [Algebra.algebraMap_eq_smul_one]
  refine involution_mul_self_of_pullback P W hadd lam _ (n : ℚ) ?_
  show comp0 A (W.dual P) (W.dual P) (comp0 A A (W.dual P) (homToHom0 f) (homToHom0 lam))
      (W.dual0 P hadd (CategoryTheory.End.of (homToHom0 f))).asHom = (n : ℚ) • homToHom0 lam
  rw [dual0_homToHom0 P W hadd]
  dsimp only
  rw [comp0_homToHom0, comp0_homToHom0, Category.assoc, hint, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- **`f† = n f⁻¹`.** Under the hypotheses of `involution_mul_self_eq_natCast`, if moreover
`n ≠ 0` and `f` is integral over `ℚ` in `End⁰(A)`, then `f` is a unit of `End⁰(A)` and its
Rosati image is `n f⁻¹`. -/
theorem involution_eq_smul_inverse (hadd : W.Additivity P) [HasRationalInverse P W lam]
    (L : LineBundle A.X.left)
    (B : LineBundle (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (evaluationB : tensorObj ((Scheme.Modules.pullback (unitSection A)).obj L.obj) B.obj ≅
      structureSheaf (Scheme.Spec.obj (Opposite.op (CommRingCat.of k))))
    (M : LineBundle A.X.left)
    (evaluation : tensorObj (LineBundle.normalize P.preservation A.X.hom (unitSection A)
      (unitSection_comp A) L B evaluationB).obj.carrier M.obj ≅ structureSheaf A.X.left)
    (hlam : (groupHom lam).hom.hom =
      mumfordSchemeMapOfLineBundle P.preservation A L B evaluationB M evaluation
        P.square W.hasDual)
    (f : A ⟶ A) (n : ℕ) (hn : n ≠ 0)
    (hcl : ((LineBundle.pullback (hom f)).obj L).classOf = n • L.classOf)
    (hf : IsIntegral ℚ (CategoryTheory.End.of (homToHom0 f) : End0 A)) :
    IsUnit (CategoryTheory.End.of (homToHom0 f) : End0 A) ∧
      involution P W hadd lam (CategoryTheory.End.of (homToHom0 f)) =
        (n : ℚ) • Ring.inverse (CategoryTheory.End.of (homToHom0 f) : End0 A) :=
  PositiveFormSimilitude.isUnit_and_eq_smul_inverse _ hf (Nat.cast_ne_zero.mpr hn)
    (involution_mul_self_eq_natCast P k A W lam hadd L B evaluationB M evaluation hlam f n hcl)

end Langlands.AbelianVariety.MumfordPullbackRelation
