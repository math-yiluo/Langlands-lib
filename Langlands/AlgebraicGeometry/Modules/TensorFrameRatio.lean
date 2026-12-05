import Langlands.AlgebraicGeometry.Modules.EqualCompositeTensor
import Langlands.AlgebraicGeometry.Modules.PullbackFrameEvaluation
import Langlands.AlgebraicGeometry.Modules.StructureUnitScalars

/-! # Ratios of frames through a tensor decomposition -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.SchemeModule Langlands.SchemeModule.RigidifiedModule

namespace Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

local notation "pb" => Scheme.Modules.pullback

variable {U X Z : Scheme.{u}}

/-- Evaluating two frames of the same pullback at a point and comparing them gives the
pullback of their comparison automorphism. -/
lemma structureAutPullback_frames (b : U ⟶ X) {p : X ⟶ Z} {p' : U ⟶ Z} (hp : b ≫ p = p')
    {M : Z.Modules} (F G : (pb p).obj M ≅ structureModule X) :
    structureAutPullback b (F.symm ≪≫ G) =
      (evaluateFrame b hp F).symm ≪≫ evaluateFrame b hp G := by
  ext1
  simp [evaluateFrame, structureAutPullback]

/-- Evaluating a frame precomposed with the pullback of an isomorphism of modules. -/
lemma evaluateFrame_mapIso (b : U ⟶ X) {p : X ⟶ Z} {p' : U ⟶ Z} (hp : b ≫ p = p')
    {M M' : Z.Modules} (Θ : M ≅ M') (G : (pb p).obj M' ≅ structureModule X) :
    evaluateFrame b hp ((pb p).mapIso Θ ≪≫ G) = (pb p').mapIso Θ ≪≫ evaluateFrame b hp G := by
  have key : (compIso b p p' hp M).inv ≫ (pb b).map ((pb p).map Θ.hom) =
      (pb p').map Θ.hom ≫ (compIso b p p' hp M').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, compIso_hom, compHom_naturality, Category.assoc,
      ← compIso_hom, Iso.hom_inv_id, Category.comp_id]
  ext1
  simp only [evaluateFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% key]

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})

/-- Evaluating a tensor trivialization at a point gives the tensor trivialization of the
evaluated frames. -/
lemma evaluateFrame_tensorPullbackTrivialization (b : U ⟶ X) {p : X ⟶ Z} {p' : U ⟶ Z}
    (hp : b ≫ p = p') {M N : Z.Modules} (ν : (pb p).obj M ≅ structureModule X)
    (Ψ : (pb p).obj N ≅ structureModule X) :
    evaluateFrame b hp (tensorPullbackTrivialization preservation p ν Ψ) =
      tensorPullbackTrivialization preservation p' (evaluateFrame b hp ν)
        (evaluateFrame b hp Ψ) := by
  have key : (compIso b p p' hp (tensorObj M N)).inv ≫
      (pb b).map (pullbackTensorComparisonApp p M N) ≫
        pullbackTensorComparisonApp b ((pb p).obj M) ((pb p).obj N) =
      pullbackTensorComparisonApp p' M N ≫
        tensorMap (compIso b p p' hp M).inv (compIso b p p' hp N).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, compIso_hom, compHom_tensor, Category.assoc,
      Category.assoc, tensorMap_comp, ← compIso_hom, ← compIso_hom, Iso.hom_inv_id,
      Iso.hom_inv_id]
    change _ = _ ≫ _ ≫ (tensorFunctor U).map (𝟙 (_, _))
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  ext1
  have h := tensorPullbackTrivialization_pullback_hom preservation p b ν Ψ
  simp only [evaluateFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [h, reassoc_of% key, ← Category.assoc (tensorMap _ _), tensorMap_comp]
  rfl

/-- Changing the first frame of a tensor trivialization by an automorphism of the
structure module composes the trivialization with it. -/
lemma tensorPullbackTrivialization_trans_left (p : X ⟶ Z) {M N : Z.Modules}
    (ν : (pb p).obj M ≅ structureModule X) (Ψ : (pb p).obj N ≅ structureModule X)
    (θ : structureModule X ≅ structureModule X) :
    tensorPullbackTrivialization preservation p (ν ≪≫ θ) Ψ =
      tensorPullbackTrivialization preservation p ν Ψ ≪≫ θ := by
  ext1
  simp only [tensorPullbackTrivialization, Iso.trans_hom, Iso.app_hom, asIso_hom,
    Functor.mapIso_hom, Category.assoc]
  change _ ≫ tensorMap (ν.hom ≫ θ.hom) (Ψ.hom ≫ 𝟙 _) ≫ _ =
    _ ≫ tensorMap ν.hom Ψ.hom ≫ _ ≫ θ.hom
  rw [← tensorMap_comp, Category.assoc, tensorUnitMap_hom]
  erw [Category.comp_id]

/-- Changing the second frame of a tensor trivialization by an automorphism of the
structure module composes the trivialization with it. -/
lemma tensorPullbackTrivialization_trans_right (p : X ⟶ Z) {M N : Z.Modules}
    (ν : (pb p).obj M ≅ structureModule X) (Ψ : (pb p).obj N ≅ structureModule X)
    (θ : structureModule X ≅ structureModule X) :
    tensorPullbackTrivialization preservation p ν (Ψ ≪≫ θ) =
      tensorPullbackTrivialization preservation p ν Ψ ≪≫ θ := by
  ext1
  simp only [tensorPullbackTrivialization, Iso.trans_hom, Iso.app_hom, asIso_hom,
    Functor.mapIso_hom, Category.assoc]
  change _ ≫ tensorMap (ν.hom ≫ 𝟙 _) (Ψ.hom ≫ θ.hom) ≫ _ =
    _ ≫ tensorMap ν.hom Ψ.hom ≫ _ ≫ θ.hom
  rw [← tensorMap_comp, Category.assoc, tensorUnitMap_hom]
  erw [Category.id_comp]

variable {L M N : Z.Modules} (Θ : M ≅ tensorObj N L)

/-- The automorphism of the structure module comparing a frame `Ψ₁` of `p^* M` with the
frame obtained from frames `ν` of `p^* N` and `Ψ₂` of `p^* L` through `Θ : M ≅ N ⊗ L`. -/
def tensorFrameRatio (p : X ⟶ Z) (ν : (pb p).obj N ≅ structureModule X)
    (Ψ₁ : (pb p).obj M ≅ structureModule X) (Ψ₂ : (pb p).obj L ≅ structureModule X) :
    structureModule X ≅ structureModule X :=
  Ψ₁.symm ≪≫ (pb p).mapIso Θ ≪≫ tensorPullbackTrivialization preservation p ν Ψ₂

/-- Evaluating all three frames at a point evaluates the ratio. -/
theorem tensorFrameRatio_pullback (b : U ⟶ X) {p : X ⟶ Z} {p' : U ⟶ Z} (hp : b ≫ p = p')
    (ν : (pb p).obj N ≅ structureModule X) (Ψ₁ : (pb p).obj M ≅ structureModule X)
    (Ψ₂ : (pb p).obj L ≅ structureModule X) :
    structureAutPullback b (tensorFrameRatio preservation Θ p ν Ψ₁ Ψ₂) =
      tensorFrameRatio preservation Θ p' (evaluateFrame b hp ν) (evaluateFrame b hp Ψ₁)
        (evaluateFrame b hp Ψ₂) := by
  rw [tensorFrameRatio, structureAutPullback_frames b hp, evaluateFrame_mapIso,
    evaluateFrame_tensorPullbackTrivialization]
  rfl

/-- Changing the first frame by `θ` multiplies the ratio by the inverse of `θ`. -/
lemma tensorFrameRatio_trans_first (p : X ⟶ Z) (ν : (pb p).obj N ≅ structureModule X)
    (Ψ₁ : (pb p).obj M ≅ structureModule X) (Ψ₂ : (pb p).obj L ≅ structureModule X)
    (θ : structureModule X ≅ structureModule X) :
    tensorFrameRatio preservation Θ p ν (Ψ₁ ≪≫ θ) Ψ₂ =
      θ.symm ≪≫ tensorFrameRatio preservation Θ p ν Ψ₁ Ψ₂ := by
  simp [tensorFrameRatio]

/-- Changing the frame of `p^* N` by `θ` multiplies the ratio by `θ`. -/
lemma tensorFrameRatio_trans_left (p : X ⟶ Z) (ν : (pb p).obj N ≅ structureModule X)
    (Ψ₁ : (pb p).obj M ≅ structureModule X) (Ψ₂ : (pb p).obj L ≅ structureModule X)
    (θ : structureModule X ≅ structureModule X) :
    tensorFrameRatio preservation Θ p (ν ≪≫ θ) Ψ₁ Ψ₂ =
      tensorFrameRatio preservation Θ p ν Ψ₁ Ψ₂ ≪≫ θ := by
  simp only [tensorFrameRatio, tensorPullbackTrivialization_trans_left, Iso.trans_assoc]

/-- Changing the frame of `p^* L` by `θ` multiplies the ratio by `θ`. -/
lemma tensorFrameRatio_trans_right (p : X ⟶ Z) (ν : (pb p).obj N ≅ structureModule X)
    (Ψ₁ : (pb p).obj M ≅ structureModule X) (Ψ₂ : (pb p).obj L ≅ structureModule X)
    (θ : structureModule X ≅ structureModule X) :
    tensorFrameRatio preservation Θ p ν Ψ₁ (Ψ₂ ≪≫ θ) =
      tensorFrameRatio preservation Θ p ν Ψ₁ Ψ₂ ≪≫ θ := by
  simp only [tensorFrameRatio, tensorPullbackTrivialization_trans_right, Iso.trans_assoc]

end Langlands.Scheme.Modules
