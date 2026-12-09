import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticSection
import Langlands.Cohomology.ArtinComparison.SheafTensorScalar
import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.StructureMorphism
import StacksFrontier.AlgebraicGeometry.RelativeProjTwists.DegreeSection

/-! # Linearity of the analytified hyperplane equation -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.ProjectiveSpace
open Langlands.AlgebraicGeometry (ProjectiveCoordinateRing projectiveSpaceGrading)
open Langlands.AlgebraicGeometry.PointTopology (rationalPointEquiv)
open Stacks.ProjectiveCohomology Stacks.ProjTwistSection
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace Langlands.Cohomology.ArtinComparison

attribute [local implicit_reducible] TopCat.Sheaf Langlands.AlgebraicGeometry.ProjectiveSpace
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "A" n => projectiveSpaceGrading ℂ n

private abbrev polynomialProjective (n : ℕ) : Over (Spec (.of ℂ)) :=
  Over.mk (projModelToSpec ℂ n)

private abbrev schemeBaseConstant (Y : Over (Spec (.of ℂ))) (a : ℂ) : Γ(Y.left, ⊤) :=
  Y.hom.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv a)

private abbrev schemeConstantSmul (Y : Over (Spec (.of ℂ))) (F : Y.left.Modules) (a : ℂ) :
    F ⟶ F :=
  smulEnd isTerminalTop.op (fun U r s => mul_comm (G := Γ(Y.left, U.unop)) r s) F
    (schemeBaseConstant Y a)

private theorem polynomialProjectiveStructure_eq (n : ℕ) :
    projModelToSpec ℂ n = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff ℂ n := by
  unfold projModelToSpec Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  congr 2
  apply CommRingCat.hom_ext
  refine RingHom.ext fun a => Subtype.ext ?_
  exact (Stacks.AlgebraicGeometry.ProjEulerSequence.coe_projZeroRingHom'_algebraMap ℂ n a).symm

private theorem hyperplaneEquation_sub_smul {n : ℕ} (s t : Fin (n + 2) → ℂ) (a : ℂ) :
    (hyperplaneEquation (t - a • s) : ProjectiveCoordinateRing ℂ (n + 1)) =
      (hyperplaneEquation t : ProjectiveCoordinateRing ℂ (n + 1)) -
        MvPolynomial.C a * (hyperplaneEquation s : ProjectiveCoordinateRing ℂ (n + 1)) := by
  simp only [hyperplaneEquation_coe, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul,
    mul_smul, Finset.sum_sub_distrib, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem polynomialHyperplaneSection_sub_smul {n : ℕ}
    (s t : Fin (n + 2) → ℂ) (a : ℂ) :
    hyperplaneSectionHom (t - a • s) =
      hyperplaneSectionHom t - hyperplaneSectionHom s ≫
        schemeConstantSmul (polynomialProjective (n + 1)) (twistingModule (A (n + 1)) 1) a := by
  let Y := polynomialProjective (n + 1)
  let L := twistingModule (A (n + 1)) 1
  let f := hyperplaneSectionHom (t - a • s)
  let g := hyperplaneSectionHom t - hyperplaneSectionHom s ≫ schemeConstantSmul Y L a
  change f = g
  apply L.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  suffices h : (L.unitHomEquiv f).eval (op ⊤) = (L.unitHomEquiv g).eval (op ⊤) by
    intro U
    simpa only [PresheafOfModules.sections_property] using!
      congrArg (fun v => L.val.map (isTerminalTop.op.to U) v) h
  have hsection (v : Fin (n + 2) → ℂ) :
      (hyperplaneSectionHom v).val.app (op ⊤) (1 : Y.left.ringCatSheaf.obj.obj (op ⊤)) =
        degreeSection (A (n + 1)) 1 (hyperplaneEquation v) := by
    change (L.unitHomEquiv (hyperplaneSectionHom v)).eval (op ⊤) = _
    rw [hyperplaneSectionHom, Equiv.apply_symm_apply]
    exact Stacks.SheafOfModules.sectionsOfTop_eval_top L _
  change (hyperplaneSectionHom (t - a • s)).val.app (op ⊤) (1 : Y.left.ringCatSheaf.obj.obj (op ⊤)) =
    (hyperplaneSectionHom t).val.app (op ⊤) (1 : Y.left.ringCatSheaf.obj.obj (op ⊤)) -
      (Y.left.ringCatSheaf.obj.map (isTerminalTop.op.to (op ⊤)) (schemeBaseConstant Y a)) •
        (hyperplaneSectionHom s).val.app (op ⊤) (1 : Y.left.ringCatSheaf.obj.obj (op ⊤))
  have hid : isTerminalTop.op.to (op (⊤ : Y.left.Opens)) = 𝟙 _ :=
    isTerminalTop.op.hom_ext _ _
  have hr : Y.left.ringCatSheaf.obj.map (isTerminalTop.op.to (op ⊤)) (schemeBaseConstant Y a) =
      schemeBaseConstant Y a := by
    rw [hid]
    exact congrArg (fun p => p (schemeBaseConstant Y a)) (Y.left.ringCatSheaf.obj.map_id (op ⊤))
  rw [hr, hsection, hsection, hsection]
  apply Subtype.ext
  funext x
  change (degreeSection (A (n + 1)) 1 (hyperplaneEquation (t - a • s))).1 x =
    (degreeSection (A (n + 1)) 1 (hyperplaneEquation t)).1 x -
      HomogeneousLocalization.val ((schemeBaseConstant Y a).1 x) •
        (degreeSection (A (n + 1)) 1 (hyperplaneEquation s)).1 x
  have hscalar : HomogeneousLocalization.val ((schemeBaseConstant Y a).1 x) =
      algebraMap (ProjectiveCoordinateRing ℂ (n + 1))
        (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) (MvPolynomial.C a) := by
    change HomogeneousLocalization.val (((projModelToSpec ℂ (n + 1)).appTop
      ((Scheme.ΓSpecIso (.of ℂ)).inv a)).1 x) = _
    rw [polynomialProjectiveStructure_eq]
    exact Stacks.AlgebraicGeometry.ProjEulerSequence.projToSpecCoeff_appTop_val ℂ (n + 1) a x.1
  rw [Stacks.AlgebraicGeometry.ProjTwistSections.degreeSection_apply,
    Stacks.AlgebraicGeometry.ProjTwistSections.degreeSection_apply,
    Stacks.AlgebraicGeometry.ProjTwistSections.degreeSection_apply, hscalar,
    IsScalarTower.algebraMap_smul]
  let ι := LocalizedModule.mkLinearMap x.1.asHomogeneousIdeal.toIdeal.primeCompl
    (ProjectiveCoordinateRing ℂ (n + 1))
  change ι (hyperplaneEquation (t - a • s) : ProjectiveCoordinateRing ℂ (n + 1)) =
    ι (hyperplaneEquation t : ProjectiveCoordinateRing ℂ (n + 1)) -
      MvPolynomial.C a • ι (hyperplaneEquation s : ProjectiveCoordinateRing ℂ (n + 1))
  rw [hyperplaneEquation_sub_smul, ← smul_eq_mul, map_sub, map_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem scalarRestrictions {X Z : TopCat} (f : X ⟶ Z)
    {S : Z.Sheaf RingCat} {R : X.Sheaf RingCat}
    (ψ : S ⟶ (TopCat.Sheaf.pushforward RingCat f).obj R)
    (a : S.obj.obj (op ⊤)) (b : R.obj.obj (op ⊤))
    (h : ψ.hom.app (op ⊤) a = b) (U : (Opens Z)ᵒᵖ) :
    R.obj.map (isTerminalTop.op.to (op ((Opens.map f).obj U.unop))) b =
      ψ.hom.app U (S.obj.map (isTerminalTop.op.to U) a) := by
  let i : op (⊤ : Opens Z) ⟶ U := isTerminalTop.op.to U
  have hi : (Opens.map f).op.map i = isTerminalTop.op.to _ :=
    isTerminalTop.op.hom_ext _ _
  calc
    _ = R.obj.map ((Opens.map f).op.map i) b := congrArg (fun p => R.obj.map p b) hi.symm
    _ = _ := by
      rw [← h]
      exact congrArg (fun p => p a) (ψ.hom.naturality i).symm

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialProjectivePushforward_map_const (n : ℕ)
    (F : (polynomialProjective n).left.Modules) (a : ℂ) :
    (Scheme.Modules.pushforward (projModelIso ℂ n).hom).map
        (schemeConstantSmul (polynomialProjective n) F a) =
      schemeConstantSmul (P n) ((Scheme.Modules.pushforward (projModelIso ℂ n).hom).obj F) a := by
  let v : (polynomialProjective n).left ⟶ (P n).left := (projModelIso ℂ n).hom
  have hv : v ≫ (P n).hom = (polynomialProjective n).hom := by
    change v ≫ (_ ≫ 𝟙 _) = _
    rw [Category.comp_id]
    exact projModelIso_hom_structureMorphism ℂ n
  have htop : v.toRingCatSheafHom.hom.app (op ⊤) (schemeBaseConstant (P n) a) =
      schemeBaseConstant (polynomialProjective n) a := by
    change (v ≫ (P n).hom).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv a) = _
    exact congrArg (fun p => p.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv a)) hv
  exact pushforward_map_smulEnd v.toRingCatSheafHom isTerminalTop.op isTerminalTop.op
    (fun U r s => mul_comm (G := Γ((P n).left, U.unop)) r s)
    (fun U r s => mul_comm (G := Γ((polynomialProjective n).left, U.unop)) r s) _ _
    (scalarRestrictions v.base v.toRingCatSheafHom _ _ htop) F

private abbrev analyticConstant (Y : Over (Spec (.of ℂ))) (a : ℂ) :
    (complexHolomorphicRings Y).obj.obj (op ⊤) :=
  algebraMap ℂ (complexHolomorphicSections Y ⊤) a

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem complexModuleAnalytification_map_const (Y : Over (Spec (.of ℂ)))
    (F : Y.left.Modules) (a : ℂ) :
    (complexModuleAnalytification Y).map (schemeConstantSmul Y F a) =
      ringedSpaceSmulEnd (complexRingedSpace Y) ((complexModuleAnalytification Y).obj F)
        (analyticConstant Y a) := by
  let ψ := complexAnalytificationRingMap Y
  have htop : ψ.hom.app (op ⊤) (schemeBaseConstant Y a) = analyticConstant Y a := by
    change complexAnalytification Y ⊤ (schemeBaseConstant Y a) = _
    apply Subtype.ext
    funext x
    change complexLocalValue Y ⊤ (schemeBaseConstant Y a) x.1 = a
    let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
    let p := (rationalPointEquiv ℂ Y).symm x.1
    change Langlands.AlgebraicGeometry.PointManifold.localValue Y (Y.hom ⁻¹ᵁ ⊤)
      (Y.hom.app ⊤ (e.inv a)) p = a
    exact (Langlands.AlgebraicGeometry.PointManifold.localValue_base
      (X := Y) (e.inv a) p).trans (e.inv_hom_id_apply a)
  let : (SheafOfModules.pushforward.{0} (F := Opens.map (complexPointToScheme Y))
      (J := Opens.grothendieckTopology Y.left.toTopCat)
      (K := Opens.grothendieckTopology (complexPoints Y)) ψ).IsRightAdjoint :=
    (complexModuleAnalytificationAdjunction Y).isRightAdjoint
  exact pullback_map_smulEnd (F := Opens.map (complexPointToScheme Y))
    (J := Opens.grothendieckTopology Y.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints Y)) ψ isTerminalTop.op isTerminalTop.op
    (fun U r s => mul_comm (G := Γ(Y.left, U.unop)) r s)
    (fun U r s => mul_comm (G := complexHolomorphicSections Y U.unop) r s) _ _
    (scalarRestrictions (complexPointToScheme Y) ψ _ _ htop) F

/-- Analytifying a linear form with coefficient vector `t - a • s` gives the corresponding
scalar combination of the analytic sections for `s` and `t`. -/
def ProjectiveHyperplaneAnalyticLinearStatement : Prop :=
  ∀ (n : ℕ) (s t : Fin (n + 2) → ℂ) (a : ℂ),
    complexProjectiveHyperplaneSection (t - a • s) =
      complexProjectiveHyperplaneSection t - complexProjectiveHyperplaneSection s ≫
        ringedSpaceSmulEnd (complexRingedSpace (P (n + 1))) _ (analyticConstant (P (n + 1)) a)

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem projectiveHyperplaneAnalyticLinear : ProjectiveHyperplaneAnalyticLinearStatement := by
  intro n s t a
  let D := Scheme.Modules.pushforward (projModelIso ℂ (n + 1)).hom
  let An := complexModuleAnalytification (P (n + 1))
  let : An.IsLeftAdjoint := (complexModuleAnalytificationAdjunction (P (n + 1))).isLeftAdjoint
  let : An.Additive := Functor.additive_of_preservesBinaryBiproducts An
  let F := D ⋙ An
  let L := twistingModule (projectiveSpaceGrading ℂ (n + 1)) 1
  let c := schemeConstantSmul (polynomialProjective (n + 1)) L a
  have hc : F.map c =
      ringedSpaceSmulEnd (complexRingedSpace (P (n + 1))) (F.obj L)
        (analyticConstant (P (n + 1)) a) := by
    change An.map (D.map c) = _
    exact (congrArg An.map (polynomialProjectivePushforward_map_const (n + 1) L a)).trans
      (complexModuleAnalytification_map_const (P (n + 1)) (D.obj L) a)
  have h := polynomialHyperplaneSection_sub_smul s t a
  unfold complexProjectiveHyperplaneSection
  change _ ≫ F.map (hyperplaneSectionHom (t - a • s)) ≫ _ =
    _ ≫ F.map (hyperplaneSectionHom t) ≫ _ -
      (_ ≫ F.map (hyperplaneSectionHom s) ≫ _) ≫ _
  rw [h, F.map_sub, F.map_comp, hc, Preadditive.sub_comp, Preadditive.comp_sub]
  simp only [Category.assoc]
  congr 3
  exact smulEnd_comp isTerminalTop.op
    (fun U r s => mul_comm (G := complexHolomorphicSections (P (n + 1)) U.unop) r s)
    _ (analyticConstant (P (n + 1)) a)

end Langlands.Cohomology.ArtinComparison
