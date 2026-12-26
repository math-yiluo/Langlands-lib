import Langlands.Ngo.Hitchin.PicardModel.FrameConnected
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Geometrically connected schemes of sections -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry (geometricallyConnected_of_surjective_baseChange)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.FrameWeil

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
    (V : Over X) [IsAffineHom V.hom] [Smooth V.hom] [GeometricallyConnected V.hom]
    (R : PresheafTorsor.SmoothAffineModel (restricted p V))

private theorem geometric_fibre (k : Type u) [Field k] [IsAlgClosed k]
    (j : Spec (.of k) ⟶ Y) : ConnectedSpace ↥(pullback R.scheme.hom j) := by
  obtain ⟨D, _, _, _, _, i, hi⟩ := chart p k j
  let W := (Over.pullback i).obj V
  have : IsAffineHom W.hom := MorphismProperty.pullback_snd _ _ ‹IsAffineHom V.hom›
  have : IsAffine W.left := isAffine_of_isAffineHom W.hom
  have : Smooth W.hom := MorphismProperty.pullback_snd _ _ ‹Smooth V.hom›
  have : GeometricallyConnected W.hom :=
    MorphismProperty.pullback_snd _ _ ‹GeometricallyConnected V.hom›
  let e : (schemeYoneda _).obj (affineWeilRestriction k D W) ≅
      (Over.map j).op ⋙ restricted p V :=
    affineWeilRestrictionPresheafIso k D W ≪≫
      Functor.isoWhiskerLeft (Over.pullback (Spec.algebraMap k D)).op
        (schemeYonedaBaseChangeIso i V) ≪≫
      (weilRestrictionBaseChangePresheafIso hi ((schemeYoneda _).obj V)).symm
  let e' : (schemeYoneda _).obj ((Over.pullback j).obj R.scheme) ≅
      (Over.map j).op ⋙ restricted p V :=
    schemeYonedaBaseChangeIso j R.scheme ≪≫ Functor.isoWhiskerLeft (Over.map j).op
      ((Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _) R.represents)
  let E := (schemeYoneda _).preimageIso (e ≪≫ e'.symm)
  exact ((Over.forget _).mapIso E).hom.homeomorph.connectedSpace_iff.mp (affine_connected k D W)

/-- Restriction of scalars of a smooth affine morphism with geometrically
connected fibres along a finite locally free morphism has geometrically
connected fibres. -/
theorem geometric : GeometricallyConnected R.scheme.hom := by
  constructor
  intro k _ j U fst snd h
  let K := AlgebraicClosure k
  let i := Spec.algebraMap k K
  have : Surjective i := by
    constructor
    exact fun _ => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩
  let H := (IsPullback.of_hasPullback snd i).paste_horiz h
  have : ConnectedSpace ↥(pullback snd i) :=
    H.isoPullback.hom.homeomorph.connectedSpace_iff.mpr (geometric_fibre p V R K (i ≫ j))
  exact (pullback.fst snd i).surjective.connectedSpace (pullback.fst snd i).continuous

/-- A torsor has geometrically connected fibres if its group does. -/
theorem torsor_geometric {G : GroupScheme X} [GeometricallyConnected G.X.hom]
    (P : FppfTorsor G) : GeometricallyConnected P.X.hom := by
  have h : (ModObj.leftSMul G.X P.X).left ≫ pullback.snd P.X.hom P.X.hom =
      pullback.snd G.X.hom P.X.hom :=
    congrArg CommaMorphism.left (ModObj.leftSMul_snd (M := G.X) (X := P.X))
  have : IsIso (ModObj.leftSMul G.X P.X).left :=
    inferInstanceAs (IsIso ((Over.forget X).map (ModObj.leftSMul G.X P.X)))
  have : GeometricallyConnected (pullback.snd P.X.hom P.X.hom) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
      (ModObj.leftSMul G.X P.X).left, h]
    infer_instance
  exact geometricallyConnected_of_surjective_baseChange P.X.hom P.X.hom

end Langlands.Ngo.Hitchin.FrameWeil
