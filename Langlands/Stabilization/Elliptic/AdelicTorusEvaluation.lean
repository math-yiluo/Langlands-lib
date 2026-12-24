import Langlands.Stabilization.Elliptic.AdelicTorusTransfer
import Langlands.Stabilization.Elliptic.AdelicTorusCoordinates
import Langlands.Stabilization.Elliptic.AdelicTorusLocalCompatibility
import Langlands.Global.HeckeNormPowerGaloisInvariance
import Langlands.ClassFieldTheory.Global.IdeleCohomology

/-! Evaluation of a cocharacter over the geometric adèles. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Endoscopy Endoscopy.LocalDuality
open ClassFieldTheory.Global TensorGaloisPoint

attribute [local instance] relativeIdeleAction relativeIdeleClassAction

variable (F : Type) [Field F] [NumberField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

section Evaluation

variable (E : Type) [Field E] [NumberField E] [Algebra F E]

/-- Cocharacter lattice over the chosen finite field extension. -/
abbrev lattice := cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)

/-- An idèle viewed in the tensor description of the adèles. -/
def tensorUnit : Ideles E →* (E ⊗[F] Adeles F)ˣ :=
  Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom

theorem tensorUnit_smul (g : Gal(E/F)) (u : Ideles E) :
    tensorUnit F E (g • u) = Units.map (coefficientConjugate F E (Adeles F) g).toMonoidHom
      (tensorUnit F E u) := by
  apply Units.ext
  change (numberFieldAdeleTensorEquiv F E).symm
    (AdelicFunctoriality.adeleEquiv g.toRingEquiv u.val) = _
  rw [← AdeleGalois.ringEquiv_eq_adeleEquiv]
  exact (numberFieldAdeleTensorEquiv F E).symm_apply_apply _

variable [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- Extension from finite to geometric adèles. -/
def extendTensor : E ⊗[F] Adeles F →ₐ[F] AlgebraicClosure F ⊗[F] Adeles F :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom F E (AlgebraicClosure F))
    (AlgHom.id F (Adeles F))

/-- Evaluation before taking the quotient by the diagonal. -/
def evaluate (x : lattice F T E) : Ideles E →* OverAdeles F T.toGrp :=
  (Lie.affineMap T.toGrp (extendTensor F E)).comp
    ((WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)).comp
      (tensorUnit F E))

theorem evaluate_apply (x : lattice F T E) (u : Ideles E) :
    evaluate F T E x u = Lie.affineMap T.toGrp (extendTensor F E)
      (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)
        (tensorUnit F E u)) := by
  simp only [evaluate, MonoidHom.comp_apply]

theorem evaluate_add (hs : IsSplitTorus
    ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (x y : lattice F T E) (u : Ideles E) :
    evaluate F T E (x + y) u = evaluate F T E x u * evaluate F T E y u := by
  simp only [evaluate, MonoidHom.comp_apply]
  rw [AdelicLocalization.cocharacterValue_add F E T _ hs, map_mul]

variable [IsGalois F E]

omit [NumberField E] in
theorem extendTensor_conjugate (s : Gal(AlgebraicClosure F/F)) :
    (coefficientConjugate F (AlgebraicClosure F) (Adeles F) s).comp (extendTensor F E) =
      (extendTensor F E).comp (coefficientConjugate F E (Adeles F) (s.restrictNormal E)) := by
  apply Algebra.TensorProduct.ext'
  intro a v
  simp only [AlgHom.comp_apply, extendTensor, Algebra.TensorProduct.map_tmul,
    coefficientConjugate_tmul]
  exact congrArg (fun w => w ⊗ₜ[F] v) (s.restrictNormal_commutes E a).symm

omit [NumberField E] in
private theorem extendPoint_conjugate (s : Gal(AlgebraicClosure F/F))
    (p : Lie.AffinePoints T.toGrp (E ⊗[F] Adeles F)) :
    conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp s
      (Lie.affineMap T.toGrp (extendTensor F E) p) =
    Lie.affineMap T.toGrp (extendTensor F E)
      (Lie.affineMap T.toGrp (coefficientConjugate F E (Adeles F) (s.restrictNormal E)) p) := by
  unfold conjugate
  rw [← Lie.affineMap_comp, extendTensor_conjugate, Lie.affineMap_comp]

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    [IsGalois F E] [NumberField E] in
private theorem conjugate_algebraMap (g : Gal(E/F)) (a : E) :
    coefficientConjugate F E (Adeles F) g (algebraMap E (E ⊗[F] Adeles F) a) =
      algebraMap E (E ⊗[F] Adeles F) (g a) :=
  coefficientConjugate_tmul F E (Adeles F) g a 1

omit [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    [IsGalois F E] in
private theorem evaluate_finite (g : Gal(E/F)) (x : lattice F T E) (u : Ideles E) :
    Lie.affineMap T.toGrp (coefficientConjugate F E (Adeles F) g)
      (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F)
        (tensorUnit F E u)) =
    WeilGm.cocharacterValue F E T
      (CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F E T g x))
      (E ⊗[F] Adeles F) (tensorUnit F E (g • u)) := by
  exact (AdelicLocalization.cocharacterValue_semilinear F E T g
    (coefficientConjugate F E (Adeles F) g) (conjugate_algebraMap F E g) x
    (tensorUnit F E u)).trans
      (congrArg (WeilGm.cocharacterValue F E T
        (CommGroupScheme.groupHom (cocharacterLattice.galoisRepresentation F E T g x))
        (E ⊗[F] Adeles F)) (tensorUnit_smul F E g u).symm)

theorem evaluate_conjugate (s : Gal(AlgebraicClosure F/F)) (x : lattice F T E) (u : Ideles E) :
    conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp s (evaluate F T E x u) =
      evaluate F T E (cocharacterLattice.galoisRepresentation F E T (s.restrictNormal E) x)
        (s.restrictNormal E • u) := by
  rw [evaluate_apply, evaluate_apply, extendPoint_conjugate, evaluate_finite]

end Evaluation

end Langlands.Stabilization.Elliptic.TorusTransfer
