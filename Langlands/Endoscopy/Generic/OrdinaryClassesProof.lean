import Langlands.Endoscopy.Generic.OrdinaryClasses
import Langlands.Endoscopy.LieKernel.InnerIsometry
import Langlands.Endoscopy.LieKernel.OrdinaryImageIsometry
import Langlands.Endoscopy.Weighted.StableToralClassProof

/-! # Differentiating both legs of an ordinary diagram -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace LocalDuality TransferFactor GroupScheme.Lie GroupScheme.GaloisPointComparison
open Weighted.StableToralClassProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 5000

namespace OrdinaryClasses
variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H)
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F K)

omit [LocallyOfFiniteType G.X.hom] in
private theorem inner (φ : (BC).obj G ≅ (BC).obj S)
    (hφ : ∀ x, affinePointsBaseChangeMulEquiv F K K S (C.twist x) =
      affinePointsTarget _ φ.hom (CommAlgCat.of K K) (affinePointsBaseChangeMulEquiv F K K G x))
    {y x} (d : C.Diagram y x) :
    ∃ c : Lie.AffinePoints S K, (GeometricLie.extend K S d.z).val = adjoint S K c
      (baseChangeIsoDifferential F K φ (GeometricLie.extend K G x).val) := by
  have := d.X.isAffineHom
  have := d.target.Z.isAffineHom
  have := d.X.smooth
  have := d.X.isReduced_baseChange K
  let c := coverPoints F K C.sc d.lift
  refine ⟨c, ?_⟩
  have hg : ∀ t : affinePoints d.X.T.toGrp (CommAlgCat.of F K),
      affinePointsTarget _ (CommGroupScheme.groupHom d.b.hom ≫ d.target.Z.i) (CommAlgCat.of F K) t =
        c * C.twist (affinePointsTarget _ d.X.i (CommAlgCat.of F K) t) * c⁻¹ := by
    intro t
    unfold c
    rw [← d.inner t]
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have he := lieKernelMapLinear_targetMapLinear_eq φ C.twist hφ d.X.i _ c hg (Additive.ofMul d.X.t)
  have hx : targetMapLinear d.X.i F (Additive.ofMul d.X.t) = x := congrArg Additive.ofMul d.X.point
  have hz : targetMapLinear d.target.Z.i F
      (targetMapLinear (CommGroupScheme.groupHom d.b.hom) F (Additive.ofMul d.X.t)) = d.z :=
    congrArg Additive.ofMul ((congrArg (targetMap d.target.Z.i F) d.point).trans d.target.Z.point)
  rw [targetMapLinear_comp, LinearMap.comp_apply, hz, hx] at he
  exact he

omit [LocallyOfFiniteType G.X.hom] in
private theorem inner_iff {y x y' x'} (d : C.Diagram y x) (e : C.Diagram y' x') :
    x' ∈ stable G K x ↔ e.z ∈ stable S K d.z := by
  obtain ⟨φ,hφ⟩ := C.algebraic
  obtain ⟨c,hc⟩ := inner C φ hφ d
  obtain ⟨b,hb⟩ := inner C φ hφ e
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨b * C.twist g * c⁻¹, ?_⟩
    rw [hc, hb, adjoint_mul_apply, adjoint_inv_apply, adjoint_mul_apply,
      ← baseChangeIsoDifferential_adjoint F K φ C.twist hφ, hg]
  · rintro ⟨g,hg⟩
    refine ⟨C.twist.symm (b⁻¹ * g * c), ?_⟩
    apply (baseChangeIsoDifferential F K φ).injective
    rw [baseChangeIsoDifferential_adjoint F K φ C.twist hφ, MulEquiv.apply_symm_apply,
      adjoint_mul_apply, ← hc, adjoint_mul_apply, hg, hb, adjoint_inv_apply]

attribute [local instance] ordinaryImageIsometry_baseChangeAffine
  ordinaryImageIsometry_commBaseChangeAffine RegularChart.isAffineHom

omit [IsAlgClosed K] in
private theorem onPin_of_eq {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom]
    (p : GaloisPinningData F K A) (y : Space A) (v : lieKernel p.toSplitPinning.torus.toGrp K)
    (g : Lie.AffinePoints ((BC).obj A) K)
    (he : (kernelBaseChangeLinearEquiv F K A K).symm (GeometricLie.extend K A y).val =
      adjoint ((BC).obj A) K g (Ngo.toralVector p.toSplitPinning v)) : OnPin p y v := by
  have h := congrArg (kernelBaseChangeLinearEquiv F K A K) he
  rw [LinearEquiv.apply_symm_apply, kernelBaseChangeLinearEquiv_adjoint] at h
  refine ⟨(affineBaseChangeEquiv F K A K g)⁻¹, ?_⟩
  rw [h, adjoint_inv_apply]
  rfl

omit [IsAlgClosed K] in
private theorem torus_comp {P Q R : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom P.toGrp.X.hom] [IsAffineHom Q.toGrp.X.hom] [IsAffineHom R.toGrp.X.hom]
    (f : P ⟶ Q) (g : Q ⟶ R) (v : Additive (lieKernel P.toGrp K)) :
    targetMapLinear (CommGroupScheme.groupHom (f ≫ g)) K v =
      targetMapLinear (CommGroupScheme.groupHom g) K
        (targetMapLinear (CommGroupScheme.groupHom f) K v) := by
  change targetMapLinear (CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g) K v = _
  rw [targetMapLinear_comp, LinearMap.comp_apply]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem aligned {y z} (d : C.ImageAt y z) :
    ∃ (a : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus)
      (t : lieKernel C.pinH.toSplitPinning.torus.toGrp K),
      (∀ ν : cocharacterLattice C.pinH.toSplitPinning.torus, ν ≫ a.hom = C.ell ν) ∧
      OnPin C.pinH y t ∧ OnPin C.pinS z (targetMap (CommGroupScheme.groupHom a.hom) K t) := by
  obtain ⟨s,e,h,f,hs,hh,he⟩ := d.admissible
  have := C.pinH.toSplitPinning.isSplitTorus.isAffineHom
  have := C.pinS.toSplitPinning.isSplitTorus.isAffineHom
  let a := f ≪≫ (CB).mapIso d.a ≪≫ e.symm
  let u := (kernelBaseChangeLinearEquiv F K d.Y.T.toGrp K).symm
    (lieKernelMapLinear d.Y.T.toGrp (Algebra.ofId F K) (Additive.ofMul d.Y.t))
  let t := targetMapLinear (CommGroupScheme.groupHom f.inv) K u
  refine ⟨a, t.toMul, ?_, ?_, ?_⟩
  · intro ν
    change ν ≫ f.hom ≫ (CB).map d.a.hom ≫ e.inv = C.ell ν
    rw [← Category.assoc, ← Category.assoc, Category.assoc ν f.hom, he,
      Category.assoc, e.hom_inv_id, Category.comp_id]
    rfl
  · refine onPin_of_eq C.pinH y t.toMul
      (((BC).obj H).constantPoint (GeometricLie.sectionOver K h) _) ?_
    have hy : targetMapLinear d.Y.i F (Additive.ofMul d.Y.t) = y := congrArg Additive.ofMul d.Y.point
    refine Eq.trans ?_ (hh.targetMapLinear_eq t)
    unfold t
    rw [TransferFactor.targetMapLinear_hom_inv]
    exact (congrArg (fun v => (kernelBaseChangeLinearEquiv F K H K).symm
      (lieKernelMapLinear H (Algebra.ofId F K) v)) hy.symm).trans (baseChange_targetMapLinear d.Y.i _)
  · refine onPin_of_eq C.pinS z _ (((BC).obj S).constantPoint (GeometricLie.sectionOver K s) _) ?_
    let v := targetMapLinear (CommGroupScheme.groupHom a.hom) K t
    have hv : targetMapLinear (CommGroupScheme.groupHom e.hom) K v =
        targetMapLinear (CommGroupScheme.groupHom ((CB).map d.a.hom)) K u := by
      unfold v
      rw [← torus_comp, show a.hom ≫ e.hom = f.hom ≫ (CB).map d.a.hom by
        simp only [a, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
          e.inv_hom_id, Category.comp_id], torus_comp]
      unfold t
      rw [TransferFactor.targetMapLinear_hom_inv]
    have hz : targetMapLinear d.Z.i F
        (targetMapLinear (CommGroupScheme.groupHom d.a.hom) F (Additive.ofMul d.Y.t)) = z :=
      congrArg Additive.ofMul ((congrArg (targetMap d.Z.i F) d.point).trans d.Z.point)
    refine Eq.trans ?_ (hs.targetMapLinear_eq v)
    rw [hv]
    apply (kernelBaseChangeLinearEquiv F K S K).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (lieKernelMapLinear S (Algebra.ofId F K)) hz.symm).trans
      (baseChange_targetMapLinear_comm d.a.hom d.Z.i _).symm

end OrdinaryClasses

theorem ordinaryClasses : OrdinaryClassesStatement.{u} := by
  intro F K _ _ _ _ G S H _ _ _ _ _ _ C
  exact ⟨fun d e => OrdinaryClasses.inner_iff C d e, fun d => OrdinaryClasses.aligned C d⟩

end Langlands.Endoscopy.Generic
