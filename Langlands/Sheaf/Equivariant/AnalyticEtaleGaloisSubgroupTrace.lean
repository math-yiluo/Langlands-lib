import Langlands.Cohomology.AnalyticGaloisSiteCover
import Langlands.Cohomology.GaloisCoveringPullback
import Langlands.Cohomology.GaloisCoveringSubgroupTrace
import Langlands.Geometry.Analytic.EtaleCoverGluing
import Langlands.Geometry.Analytic.EtaleSiteRestrictionCoherence

/-! # Sheaf trace for the intermediate map of an analytic étale Galois cover -/

noncomputable section

universe u v z r

namespace Langlands.Analytic.SaturatedAtlasPresentation.AnalyticGaloisCover

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Cohomology (GaloisCovering)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y V X : LocalizedCategory.{u, v, v} (K := K)} {p : Y ⟶ X} {q : Y ⟶ V} {f : V ⟶ X}
  {Γ : Type z} [Group Γ] (G : AnalyticGaloisCover Γ p)
  (H : Subgroup Γ) (P : AnalyticGaloisCover H q)
  (hf : etale f) (hp : q ≫ f = p)

private abbrev asTest {W : LocalizedCategory.{u, v, v} (K := K)} {a : W ⟶ X}
    (ha : etale a) : EtaleSite X :=
  MorphismProperty.Over.mk ⊤ a ha

private def toSelf (U : EtaleSite X) : U ⟶ etaleSiteTop X :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _)

private abbrev pulledTests {W : LocalizedCategory.{u, v, v} (K := K)} {a : W ⟶ X}
    (ha : etale a) : EtaleSite X ⥤ EtaleSite X :=
  EtaleSite.baseChange a ⋙ EtaleSite.postcomposeEtale ha

private def toTest {W : LocalizedCategory.{u, v, v} (K := K)} {a : W ⟶ X}
    (ha : etale a) (U : EtaleSite X) : (pulledTests ha).obj U ⟶ U :=
  MorphismProperty.Over.homMk (EtaleSite.baseChangeProjection a U)
    (EtaleSite.baseChange_isPullback a U).w

private def toFixed {W : LocalizedCategory.{u, v, v} (K := K)} {a : W ⟶ X}
    (ha : etale a) (U : EtaleSite X) : (pulledTests ha).obj U ⟶ asTest ha :=
  MorphismProperty.Over.homMk ((EtaleSite.baseChange a).obj U).hom rfl

private theorem test_isPullback {W : LocalizedCategory.{u, v, v} (K := K)} {a : W ⟶ X}
    (ha : etale a) (U : EtaleSite X) :
    IsPullback (toFixed ha U) (toTest ha U) (toSelf (asTest ha)) (toSelf U) := by
  apply IsPullback.of_map_of_faithful
    (F := MorphismProperty.Over.forget etale ⊤ X ⋙ Over.forget X)
  exact (EtaleSite.baseChange_isPullback a U).flip

private theorem toTest_naturality {W : LocalizedCategory.{u, v, v} (K := K)} {a : W ⟶ X}
    (ha : etale a) {U U' : EtaleSite X} (b : U ⟶ U') :
    (pulledTests ha).map b ≫ toTest ha U' = toTest ha U ≫ b :=
  MorphismProperty.Over.Hom.ext (EtaleSite.baseChange_map_projection a b)

private theorem toFixed_naturality {W : LocalizedCategory.{u, v, v} (K := K)} {a : W ⟶ X}
    (ha : etale a) {U U' : EtaleSite X} (b : U ⟶ U') :
    (pulledTests ha).map b ≫ toFixed ha U' = toFixed ha U :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w ((EtaleSite.baseChange a).map b))

private def toIntermediate : asTest G.etale_map ⟶ asTest hf :=
  MorphismProperty.Over.homMk q hp

private theorem toIntermediate_comp :
    toIntermediate G hf hp ≫ toSelf (asTest hf) = toSelf (asTest G.etale_map) :=
  MorphismProperty.Over.Hom.ext hp

private def toIntermediateOnTest (U : EtaleSite X) :
    (pulledTests G.etale_map).obj U ⟶ (pulledTests hf).obj U :=
  (test_isPullback hf U).lift (toFixed G.etale_map U ≫ toIntermediate G hf hp)
    (toTest G.etale_map U) (by rw [Category.assoc, toIntermediate_comp, (test_isPullback G.etale_map U).w])

private theorem toIntermediateOnTest_toFixed (U : EtaleSite X) :
    toIntermediateOnTest G hf hp U ≫ toFixed hf U =
      toFixed G.etale_map U ≫ toIntermediate G hf hp :=
  (test_isPullback hf U).lift_fst _ _ _

private theorem toIntermediateOnTest_toTest (U : EtaleSite X) :
    toIntermediateOnTest G hf hp U ≫ toTest hf U = toTest G.etale_map U :=
  (test_isPullback hf U).lift_snd _ _ _

private theorem intermediate_isPullback (U : EtaleSite X) :
    IsPullback (toFixed G.etale_map U) (toIntermediateOnTest G hf hp U)
      (toIntermediate G hf hp) (toFixed hf U) := by
  refine IsPullback.of_bot ?_ (toIntermediateOnTest_toFixed G hf hp U).symm (test_isPullback hf U)
  simpa only [toIntermediateOnTest_toTest, toIntermediate_comp] using
    (test_isPullback G.etale_map U)

private def fullSiteCover :
    GaloisCovering (etaleTopology X) Γ (asTest G.etale_map) (etaleSiteTop X) :=
  G.toEtaleSiteCover (toSelf (asTest G.etale_map))

private def subgroupSiteCover :
    GaloisCovering (etaleTopology X) H (asTest G.etale_map) (asTest hf) :=
  P.toEtaleSiteCover (toIntermediate G hf hp)

private def fullOnTest (U : EtaleSite X) :
    GaloisCovering (etaleTopology X) Γ ((pulledTests G.etale_map).obj U) U :=
  (fullSiteCover G).pullback (test_isPullback G.etale_map U)

private def subgroupOnTest (U : EtaleSite X) :
    GaloisCovering (etaleTopology X) H ((pulledTests G.etale_map).obj U) ((pulledTests hf).obj U) :=
  (subgroupSiteCover G H P hf hp).pullback (intermediate_isPullback G hf hp U)

private theorem subgroupOnTest_deck (hDeck : ∀ h : H, P.deck h = G.deck (h : Γ))
    (U : EtaleSite X) (h : H) :
    (subgroupOnTest G H P hf hp U).deck h = (fullOnTest G U).deck (h : Γ) := by
  have h₀ : (subgroupSiteCover G H P hf hp).deck h = (fullSiteCover G).deck (h : Γ) := by
    apply MorphismProperty.Over.Hom.ext
    exact congrArg (fun e : Aut Y => e.asIso.hom) (hDeck h)
  apply (test_isPullback G.etale_map U).hom_ext
  · simp only [subgroupOnTest, fullOnTest, GaloisCovering.pullback_deck_fst, h₀]
  · calc
      _ = (subgroupOnTest G H P hf hp U).deck h ≫ (subgroupOnTest G H P hf hp U).p ≫
          toTest hf U :=
        congrArg ((subgroupOnTest G H P hf hp U).deck h ≫ ·)
          (toIntermediateOnTest_toTest G hf hp U).symm
      _ = toTest G.etale_map U := by
        rw [← Category.assoc, GaloisCovering.deck_comp]
        exact toIntermediateOnTest_toTest G hf hp U
      _ = _ := ((fullOnTest G U).deck_comp (h : Γ)).symm

private theorem toIntermediateOnTest_naturality {U U' : EtaleSite X} (b : U ⟶ U') :
    (pulledTests G.etale_map).map b ≫ toIntermediateOnTest G hf hp U' =
      toIntermediateOnTest G hf hp U ≫ (pulledTests hf).map b := by
  apply (test_isPullback hf U').hom_ext
  · simp only [Category.assoc, toIntermediateOnTest_toFixed, toFixed_naturality]
    rw [← Category.assoc, toFixed_naturality]
  · simp only [Category.assoc, toIntermediateOnTest_toTest, toTest_naturality]
    rw [← Category.assoc, toIntermediateOnTest_toTest]

private theorem fullOnTest_deck_naturality {U U' : EtaleSite X} (b : U ⟶ U') (γ : Γ) :
    (fullOnTest G U).deck γ ≫ (pulledTests G.etale_map).map b =
      (pulledTests G.etale_map).map b ≫ (fullOnTest G U').deck γ := by
  apply (test_isPullback G.etale_map U').hom_ext
  · simp only [Category.assoc, toFixed_naturality, fullOnTest, GaloisCovering.pullback_deck_fst]
    rw [← Category.assoc, toFixed_naturality]
  · have h (T : EtaleSite X) : (fullOnTest G T).deck γ ≫ toTest G.etale_map T =
        toTest G.etale_map T := (fullOnTest G T).deck_comp γ
    rw [Category.assoc, toTest_naturality, ← Category.assoc, h, Category.assoc, h,
      toTest_naturality]

variable (hDeck : ∀ h : H, P.deck h = G.deck (h : Γ))
  [Fintype (Γ ⧸ H)] {R : Type r} [CommRing R]

/-- The sheaf trace for the intermediate étale arrow, computed by descent of
relative deck norms on each test. -/
def subgroupSheafTrace :
    EtaleSite.restriction (ModuleCat.{r} R) hf ⋙ EtaleSite.baseChangeDirectImage f (ModuleCat.{r} R) ⟶
      𝟭 (Sheaf (etaleTopology X) (ModuleCat.{r} R)) where
  app F := ⟨{
    app U := ModuleCat.ofHom ((fullOnTest G U.unop).subgroupTraceSections F H
      (subgroupOnTest G H P hf hp U.unop) (subgroupOnTest_deck G H P hf hp hDeck U.unop))
    naturality U U' b := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact ((fullOnTest G U.unop).subgroupTraceSections_map F H
        (subgroupOnTest G H P hf hp U.unop) (subgroupOnTest_deck G H P hf hp hDeck U.unop)
        (fullOnTest G U'.unop) (subgroupOnTest G H P hf hp U'.unop)
        (subgroupOnTest_deck G H P hf hp hDeck U'.unop) (toTest_naturality G.etale_map b.unop)
        (toIntermediateOnTest_naturality G hf hp b.unop)
        (fullOnTest_deck_naturality G b.unop) s).symm }⟩
  naturality F F' a := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact ((fullOnTest G U.unop).subgroupTraceSections_naturality F H
      (subgroupOnTest G H P hf hp U.unop) (subgroupOnTest_deck G H P hf hp hDeck U.unop) a s).symm

/-- On every étale test, trace after the restriction unit is the subgroup index. -/
theorem subgroupSheafTrace_unit_apply (F : Sheaf (etaleTopology X) (ModuleCat.{r} R))
    (U : EtaleSite X) (s : F.obj.obj (op U)) :
    ((G.subgroupSheafTrace H P hf hp hDeck).app F).hom.app (op U)
      (((EtaleSite.postcomposeEtaleAdjunction f (ModuleCat.{r} R) hf).unit.app F).hom.app (op U) s) =
      Fintype.card (Γ ⧸ H) • s :=
  (fullOnTest G U).subgroupTraceSections_restrict F H
    (subgroupOnTest G H P hf hp U) (subgroupOnTest_deck G H P hf hp hDeck U)
    (toIntermediateOnTest_toTest G hf hp U) s

/-- Trace composed with the restriction unit is multiplication by the subgroup index. -/
theorem unit_comp_subgroupSheafTrace (F : Sheaf (etaleTopology X) (ModuleCat.{r} R)) :
    (EtaleSite.postcomposeEtaleAdjunction f (ModuleCat.{r} R) hf).unit.app F ≫
      (G.subgroupSheafTrace H P hf hp hDeck).app F = Fintype.card (Γ ⧸ H) • 𝟙 F := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact G.subgroupSheafTrace_unit_apply H P hf hp hDeck F U.unop s

end Langlands.Analytic.SaturatedAtlasPresentation.AnalyticGaloisCover
