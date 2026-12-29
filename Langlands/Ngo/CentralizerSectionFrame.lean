import Langlands.Ngo.CentralizerFrameIso
import Langlands.GroupScheme.CocharacterTransport

/-! # Underlying group points in a stabilizer frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Ngo.TwistedGroup

variable {S : Scheme.{u}} {T : Over S} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}

/-- View a section of the pullback to `T` as a point of the original group over `T`. -/
def overSection (H : GroupScheme S) (T : Over S)
    (z : Over.mk (𝟙 T.left) ⟶ ((baseChange T.hom).obj H).X) : T ⟶ H.X :=
  (Over.isoMk (Iso.refl _) (by simp) : T ≅ (Over.map T.hom).obj (Over.mk (𝟙 T.left))).hom ≫
    baseChangePointsEquiv T.hom H _ z

/-- The underlying morphism is obtained by projecting to the original group. -/
theorem overSection_left (H : GroupScheme S) (T : Over S)
    (z : Over.mk (𝟙 T.left) ⟶ ((baseChange T.hom).obj H).X) :
    (overSection H T z).left = z.left ≫ pullback.fst H.X.hom T.hom := by
  change 𝟙 T.left ≫ _ = _
  rw [Category.id_comp]
  rfl

private theorem overSection_chart {Y : GroupScheme S} {a : D →* Aut Y} (B : TwistedGroup ρ a)
    (s : ρ.F.obj (op T)) (z : Over.mk (𝟙 T.left) ⟶ ((baseChange T.hom).obj Y).X) :
    overSection B.bundle T (z ≫ (B.chartIso s).hom.hom.hom) = B.chart s (overSection Y T z) := by
  let R : Over T.left := Over.mk (𝟙 T.left)
  let i : T ≅ (Over.map T.hom).obj R := Over.isoMk (Iso.refl _) (by simp [R])
  have hi : basePoint (Z := T) R = i.inv := rfl
  have he : ρ.F.map i.hom.op (ρ.F.map (basePoint (Z := T) R).op s) = s := by
    rw [hi, ← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id, ρ.F.map_id]
    rfl
  rw [B.chartIso_apply]
  change i.hom ≫ baseChangePointsEquiv T.hom B.bundle R
    ((baseChangePointsEquiv T.hom B.bundle R).symm
      (B.chart (ρ.F.map (basePoint (Z := T) R).op s) (baseChangePointsEquiv T.hom Y R z))) = _
  rw [MulEquiv.apply_symm_apply, ← B.naturality, he]
  rfl

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {f : S ⟶ Spec (CommRingCat.of k)} {τ : D →* Aut G}
  (B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp τ))
  (V : RelativeVector G) (W : RelativeVector ((GroupScheme.baseChange f).obj G))
  (U : RelativeVector B.bundle)

omit [IsAffineHom G.X.hom] in
private theorem overSection_change (s : ρ.F.obj (op T))
    (z : Over.mk (𝟙 T.left) ⟶ ((baseChange (T.hom ≫ f)).obj G).X) :
    overSection B.bundle T (z ≫ (Descent.pullbackComparison f T.hom (T.hom ≫ f) rfl G).inv.hom.hom ≫
        (B.chartIso s).hom.hom.hom) = B.splitGroupFrame s (overSection G ((Over.map f).obj T) z) := by
  rw [← Category.assoc, overSection_chart, splitGroupFrame, MulEquiv.trans_apply]
  apply congrArg (B.chart s)
  apply (baseChangePointsEquiv f G T).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left, overSection_left, Over.comp_left, Category.assoc,
    Category.assoc, Descent.pullbackComparison_inv_fst, overSection_left]
  rfl

private theorem centralizer_inclusion (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ vectorScheme G) :
    (B.centralizerIso V W U s x).hom ≫
      fibreInclusion U.adjointAction (B.splitLieFrame V W U s x) ≫ (B.chartIso s).inv =
    fibreInclusion (adjointAction G) x ≫ (Descent.pullbackComparison f T.hom (T.hom ≫ f) rfl G).inv := by
  unfold centralizerIso
  exact IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp _ _ _

/-- Transport through the stabilizer isomorphism agrees on ambient points with
the split group frame. -/
theorem centralizer_overSection (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ vectorScheme G)
    (z : Over.mk (𝟙 T.left) ⟶ (fibreGroup (adjointAction G) x).X) :
    overSection B.bundle T (z ≫ (B.centralizerIso V W U s x).hom.hom.hom ≫
        (fibreInclusion U.adjointAction (B.splitLieFrame V W U s x)).hom.hom) =
      B.splitGroupFrame s (overSection G ((Over.map f).obj T)
        (z ≫ (fibreInclusion (adjointAction G) x).hom.hom)) := by
  rw [← overSection_change, Category.assoc]
  apply congrArg (overSection B.bundle T)
  apply congrArg (z ≫ ·)
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
  have h := congrArg (· ≫ (B.chartIso s).hom) (B.centralizer_inclusion V W U s x)
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using congrArg (fun i => i.hom.hom) h

end Langlands.Ngo.TwistedGroup
