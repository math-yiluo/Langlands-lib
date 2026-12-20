import Langlands.Ngo.CentralizerFrames
import Langlands.GroupScheme.StabilizerTransportProof

/-! # Centralizers in a frame of a twisted group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Ngo.TwistedGroup

private theorem range_in_frame {X : Scheme.{u}} {H G L : GroupScheme X}
    (i : H ⟶ G) (e : L ≅ G) (R : Over X) (h : R ⟶ L.X) :
    h ∈ (SubgroupFunctor.range (i ≫ e.inv)).carrier R ↔
      h ≫ e.hom.hom.hom ∈ (SubgroupFunctor.range i).carrier R := by
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  apply exists_congr
  intro y
  rw [← cancel_mono e.hom.hom.hom, Category.assoc, ← Grp.comp_hom_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {τ : D →* Aut G}
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp τ))
  (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle) {T : Over S}

omit [IsAffineHom G.X.hom] in
private theorem chartIso_point (s : ρ.F.obj (op T)) (R : Over T.left)
    (h : R ⟶ ((baseChange T.hom).obj ((baseChange f).obj G)).X) :
    baseChangePointsEquiv T.hom B.bundle R (h ≫ (B.chartIso s).hom.hom.hom) =
      B.splitGroupFrame (ρ.F.map (basePoint (Z := T) R).op s)
        (baseChangePointsEquiv f G _ (baseChangePointsEquiv T.hom _ R h)) := by
  rw [B.chartIso_apply]
  change baseChangePointsEquiv T.hom B.bundle R
    ((baseChangePointsEquiv T.hom B.bundle R).symm
      (B.chart _ (baseChangePointsEquiv T.hom _ R h))) = _
  rw [MulEquiv.apply_symm_apply, splitGroupFrame, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply]
  rfl

theorem centralizer_range (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ vectorScheme G) :
    SubgroupFunctor.range (fibreInclusion (adjointAction G) x ≫
      (Descent.pullbackComparison f T.hom (T.hom ≫ f) rfl G).inv) =
    SubgroupFunctor.range (fibreInclusion U.adjointAction (B.splitLieFrame V W U s x) ≫
      (B.chartIso s).inv) := by
  ext R h
  rw [range_in_frame, range_in_frame, mem_range_fibreInclusion_iff,
    mem_range_fibreInclusion_iff, B.chartIso_point]
  let j := Descent.pullbackTestComparison f T.hom (T.hom ≫ f) rfl R
  let i := basePoint (Z := T) R
  have hj : basePoint (Z := (Over.map f).obj T) R = j.hom ≫ (Over.map f).map i := by
    apply Over.OverMorphism.ext
    change R.hom = 𝟙 _ ≫ R.hom
    rw [Category.id_comp]
  rw [hj, Category.assoc]
  erw [Descent.pullbackComparison_points f T.hom (T.hom ≫ f) rfl G R h,
    ← SchemeAction.naturality, cancel_epi]
  rw [← B.splitLieFrame_natural, ← B.splitLieFrame_adjoint, Equiv.apply_eq_iff_eq]

/-- In a frame, the group isomorphism of the ambient groups identifies
the two centralizers of any Lie point. -/
def centralizerIso (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ vectorScheme G) :
    fibreGroup (adjointAction G) x ≅
      fibreGroup (T := T) U.adjointAction (B.splitLieFrame V W U s x) := by
  have : IsAffineHom U.X.hom := U.affine
  have : IsAffineHom (vectorScheme G).hom := (vectorPoints_spec G).1
  let d := Descent.pullbackComparison f T.hom (T.hom ≫ f) rfl G
  have hi := (isClosedSubgroup_fibreInclusion (adjointAction G) x).comp_iso d.symm
  have hj := (isClosedSubgroup_fibreInclusion U.adjointAction
    (B.splitLieFrame V W U s x)).comp_iso (B.chartIso s).symm
  exact hi.sourceIsoOfRangeEq hj (B.centralizer_range V W U s x)

end Langlands.Ngo.TwistedGroup
