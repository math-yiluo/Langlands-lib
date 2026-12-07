import Langlands.Geometry.EtaleTorsorStageTrace
import Langlands.Geometry.EtaleInverseImageTrivialFactors

/-! # Trace with reverse coefficient maps along a torsor lying over another torsor

Let `Q` be an étale `Γ`-scheme over `X` and `P` an étale `Γ`-scheme over `Z`, with a map
`f : Z ⟶ X` of bases and a `Γ`-equivariant map `w` of total schemes over `f`. Coefficient maps
`a : (proj Q)^* 𝓕 ⟶ 𝓖` and `δ : 𝓖 ⟶ (proj Q)^* 𝓕` on the total scheme of `Q` induce, through the
square comparison of inverse images, coefficient maps for `f^* 𝓕` and `w^* 𝓖` on the total
scheme of `P`. The deck coefficient maps `σ_γ^* δ`, followed by the identification of
`σ_γ^* π^*` with `π^*` and by `a`, are compatible with this passage. Hence the two composites of
the trace with reverse coefficient map and cohomological pullback along a finite geometric
torsor `P` are computed by the base-changed coefficient maps.
-/

noncomputable section

universe u wZ wW wR

namespace Langlands.Geometry.EtaleTorsorTrace

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open Langlands.Cohomology Langlands.Shimura.Coefficients Langlands.Geometry.EtalePullback
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Z : Scheme.{u}} {Γ : Type u} [Group Γ]
  (Q : Action X.Etale Γ) (P : Action Z.Etale Γ) (R : Type u) [CommRing R]
  {f : Z ⟶ X} {w : P.V.left ⟶ Q.V.left} (hw : w ≫ proj Q = proj P ≫ f)
  {𝓕 : ModuleSheaf X R} {𝓖 : ModuleSheaf Q.V.left R}

/-- The deck coefficient map of `γ` attached to `a : (proj Q)^* 𝓕 ⟶ 𝓖` and
`δ : 𝓖 ⟶ (proj Q)^* 𝓕`: the inverse image of `δ` along the deck transformation `σ_γ`, followed by
the identification `σ_γ^* (proj Q)^* 𝓕 ≅ (proj Q)^* 𝓕` and `a`. -/
def deckCoefficient (γ : Γ) (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕)
    (a : (inverseImage (proj Q) R).obj 𝓕 ⟶ 𝓖) :
    (inverseImage (deck Q γ) R).obj 𝓖 ⟶ 𝓖 :=
  (inverseImage (deck Q γ) R).map δ ≫ deckInverseImage Q R γ 𝓕 ≫ a

/-- The coefficient map on the total scheme of `P` induced by `a : (proj Q)^* 𝓕 ⟶ 𝓖`: the square
comparison `(proj P)^* f^* 𝓕 ≅ w^* (proj Q)^* 𝓕` followed by `w^* a`. -/
def squareCoefficient (a : (inverseImage (proj Q) R).obj 𝓕 ⟶ 𝓖) :
    (inverseImage (proj P) R).obj ((inverseImage f R).obj 𝓕) ⟶ (inverseImage w R).obj 𝓖 :=
  (squareInverseImageIso R f w (proj Q) (proj P) hw 𝓕).hom ≫ (inverseImage w R).map a

/-- The reverse coefficient map on the total scheme of `P` induced by
`δ : 𝓖 ⟶ (proj Q)^* 𝓕`: `w^* δ` followed by the inverse square comparison. -/
def squareReverse (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕) :
    (inverseImage w R).obj 𝓖 ⟶ (inverseImage (proj P) R).obj ((inverseImage f R).obj 𝓕) :=
  (inverseImage w R).map δ ≫ (squareInverseImageIso R f w (proj Q) (proj P) hw 𝓕).inv

/-- If `a ≫ δ = N`, then the induced coefficient map followed by the induced reverse map is
`N`. -/
theorem squareCoefficient_comp_squareReverse (a : (inverseImage (proj Q) R).obj 𝓕 ⟶ 𝓖)
    (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕) (N : ℕ) (h : a ≫ δ = N • 𝟙 _) :
    squareCoefficient Q P R hw a ≫ squareReverse Q P R hw δ = N • 𝟙 _ := by
  simp only [squareCoefficient, squareReverse, Category.assoc]
  rw [← (inverseImage w R).map_comp_assoc, h, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp,
    Preadditive.comp_nsmul, Iso.hom_inv_id]

variable {Q P R hw} in
/-- The deck identification of the torsor `P` at a sheaf pulled back from the base is a triangle
comparison of inverse images. -/
theorem deckInverseImage_eq (γ : Γ) (F : ModuleSheaf Z R) :
    deckInverseImage P R γ F =
      (projectionInverseImageIso R (proj P) (proj P) (deck P γ) (deck_comp P γ)).hom.app F :=
  rfl

variable (hσ : ∀ γ, deck P γ ≫ w = w ≫ deck Q γ)

include hσ in
/-- The deck identification of `P` at `f^* 𝓕`, conjugated by the square comparison, is the
square comparison of the deck transformations followed by `w^*` of the deck identification of
`Q` at `𝓕`. -/
theorem squareInverseImageIso_deckInverseImage (γ : Γ) :
    (inverseImage (deck P γ) R).map (squareInverseImageIso R f w (proj Q) (proj P) hw 𝓕).inv ≫
        deckInverseImage P R γ ((inverseImage f R).obj 𝓕) ≫
          (squareInverseImageIso R f w (proj Q) (proj P) hw 𝓕).hom =
      squareInverseImageMap R w w (deck Q γ) (deck P γ) (hσ γ).symm
          ((inverseImage (proj Q) R).obj 𝓕) ≫
        (inverseImage w R).map (deckInverseImage Q R γ 𝓕) := by
  have eg : deck P γ ≫ proj P ≫ f = proj P ≫ f := by
    rw [← Category.assoc, deck_comp]
  have ek : (deck P γ ≫ w) ≫ proj Q = proj P ≫ f := by
    rw [Category.assoc, hw, ← Category.assoc, deck_comp]
  have ek' : (w ≫ deck Q γ) ≫ proj Q = proj P ≫ f := by
    rw [Category.assoc, deck_comp, hw]
  -- the triangle comparison of `f` absorbs the deck identification of `P`
  have h1 := projectionInverseImageIso_paste R f (proj P ≫ f) (proj P ≫ f) (proj P) (deck P γ)
    (proj P) rfl eg rfl (deck_comp P γ) 𝓕
  -- the triangle comparison of `proj Q` along `w` and the deck transformation of `P`
  have h2 := projectionInverseImageIso_paste R (proj Q) (proj P ≫ f) (proj P ≫ f) w (deck P γ)
    (deck P γ ≫ w) hw eg ek rfl 𝓕
  -- the triangle comparison of `proj Q` along the deck transformation of `Q` and `w`
  have h3 := projectionInverseImageIso_paste R (proj Q) (proj Q) (proj P ≫ f) (deck Q γ) w
    (w ≫ deck Q γ) (deck_comp Q γ) hw ek' rfl 𝓕
  -- the two triangle comparisons of `deck Q γ` along `w`
  have h4 := projectionInverseImageIso_congr_comp R (deck Q γ) w rfl (hσ γ).symm
    ((inverseImage (proj Q) R).obj 𝓕)
  have h5 := projectionInverseImageIso_congr_top R (proj Q) (hσ γ) ek ek' 𝓕
  rw [← cancel_mono ((projectionInverseImageIso R (proj Q) (proj P ≫ f) w hw).hom.app 𝓕)]
  simp only [squareInverseImageIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    squareInverseImageMap, deckInverseImage_eq, CategoryTheory.Functor.map_comp]
  have h4' := h4
  simp only [← Iso.app_hom] at h4'
  rw [← Iso.eq_comp_inv] at h4'
  simp only [Iso.app_hom, Iso.app_inv] at h4'
  rw [← h1, ← (inverseImage (deck P γ) R).map_comp_assoc,
    ← (inverseImage (deck P γ) R).map_comp_assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id, h2, h3, ← h5]
  rw [h4', Category.assoc, Iso.inv_hom_id_app_assoc, inverseImageCongr_inv_app]

include hσ in
/-- The deck coefficient map of `P` at `γ` for the induced coefficient maps is the square
comparison of the deck transformations followed by `w^*` of the deck coefficient map of `Q` at
`γ`. -/
theorem deck_squareReverse_squareCoefficient (γ : Γ) (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕)
    (a : (inverseImage (proj Q) R).obj 𝓕 ⟶ 𝓖) :
    (inverseImage (deck P γ) R).map (squareReverse Q P R hw δ) ≫
        deckInverseImage P R γ ((inverseImage f R).obj 𝓕) ≫ squareCoefficient Q P R hw a =
      squareInverseImageMap R w w (deck Q γ) (deck P γ) (hσ γ).symm 𝓖 ≫
        (inverseImage w R).map (deckCoefficient Q R γ δ a) := by
  simp only [deckCoefficient, squareReverse, squareCoefficient, CategoryTheory.Functor.map_comp,
    Category.assoc]
  rw [reassoc_of% (squareInverseImageIso_deckInverseImage Q P R hw hσ γ),
    squareInverseImageMap_naturality_assoc]

variable [Fintype Γ] (hP : IsFiniteGeometricTorsor Z P)
  [HasDerivedCategory.{wZ} (ModuleSheaf Z R)] [HasDerivedCategory.{wW} (ModuleSheaf P.V.left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- If `a ≫ δ = N`, cohomological pullback along the projection of `P` with the induced
coefficient map, followed by the trace of `P` with the induced reverse coefficient map, is `N`
times the order of the group. -/
theorem pullback_stageTrace_square (n : ℕ) (a : (inverseImage (proj Q) R).obj 𝓕 ⟶ 𝓖)
    (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕) (N : ℕ) (h : a ≫ δ = N • 𝟙 _) :
    cohomologyPullbackWithCoefficients (proj P) R n (squareCoefficient Q P R hw a) ≫
        stageTrace P R hP n rfl ((inverseImage f R).obj 𝓕) (squareReverse Q P R hw δ) =
      (N * Fintype.card Γ) • 𝟙 _ :=
  pullback_stageTrace P R hP n rfl _ _ _ N (squareCoefficient_comp_squareReverse Q P R hw a δ N h)

include hσ in
/-- The trace of `P` with the induced reverse coefficient map, followed by cohomological
pullback along the projection of `P` with the induced coefficient map, is the sum over the group
of the pullbacks along the deck transformations of `P`, with coefficient maps the square
comparison of the deck transformations followed by `w^*` of the deck coefficient maps of `Q`. -/
theorem stageTrace_pullback_square (n : ℕ) (a : (inverseImage (proj Q) R).obj 𝓕 ⟶ 𝓖)
    (δ : 𝓖 ⟶ (inverseImage (proj Q) R).obj 𝓕) :
    stageTrace P R hP n rfl ((inverseImage f R).obj 𝓕) (squareReverse Q P R hw δ) ≫
        cohomologyPullbackWithCoefficients (proj P) R n (squareCoefficient Q P R hw a) =
      ∑ γ : Γ, cohomologyPullbackWithCoefficients (deck P γ) R n
        (squareInverseImageMap R w w (deck Q γ) (deck P γ) (hσ γ).symm 𝓖 ≫
          (inverseImage w R).map (deckCoefficient Q R γ δ a)) := by
  rw [stageTrace_pullback]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [inverseImageCongr_refl, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.comp_id, Category.id_comp]
  rw [deck_squareReverse_squareCoefficient Q P R hw hσ γ δ a]

end Langlands.Geometry.EtaleTorsorTrace
