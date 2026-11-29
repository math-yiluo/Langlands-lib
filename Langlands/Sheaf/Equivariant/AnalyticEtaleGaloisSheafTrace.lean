import Langlands.Cohomology.GaloisCoveringPullback
import Langlands.Cohomology.GaloisCoveringTrace
import Langlands.Geometry.Analytic.EtaleSiteRestrictionCoherence
import Langlands.Sheaf.Equivariant.AnalyticEtaleGaloisTrace

/-! # Sheaf trace for a finite analytic étale Galois covering -/

noncomputable section

universe u v r z

namespace Langlands.Analytic.SaturatedAtlasPresentation.AnalyticGaloisCover

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Cohomology (GaloisCovering)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {Y X : LocalizedCategory.{u, v, v} (K := K)} {p : Y ⟶ X}
  {G : Type z} [Group G] (c : AnalyticGaloisCover G p)

/-- Pull an étale test over `X` back to the cover and regard the result as a test over `X`. -/
abbrev pullbackTestFunctor : EtaleSite X ⥤ EtaleSite X :=
  EtaleSite.baseChange p ⋙ EtaleSite.postcomposeEtale c.etale_map

private def toBaseTest (U : EtaleSite X) : U ⟶ etaleSiteTop X :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _)

private def testProjection (U : EtaleSite X) : (c.pullbackTestFunctor).obj U ⟶ U :=
  MorphismProperty.Over.homMk (EtaleSite.baseChangeProjection p U)
    (EtaleSite.baseChange_isPullback p U).w

private def toCoverTest (U : EtaleSite X) : (c.pullbackTestFunctor).obj U ⟶ c.coverTest :=
  MorphismProperty.Over.homMk ((EtaleSite.baseChange p).obj U).hom rfl

private theorem coverTest_isPullback (U : EtaleSite X) :
    IsPullback (c.toCoverTest U) (c.testProjection U) c.coverToSelf (toBaseTest U) := by
  apply IsPullback.of_map_of_faithful
    (F := MorphismProperty.Over.forget etale ⊤ X ⋙ Over.forget X)
  exact (EtaleSite.baseChange_isPullback p U).flip

/-- The pullback of the covering to each étale test, viewed in the original étale site. -/
def siteCoverOnTest (U : EtaleSite X) :
    GaloisCovering (etaleTopology X) G ((c.pullbackTestFunctor).obj U) U :=
  c.siteCover.pullback (c.coverTest_isPullback U)

private theorem testProjection_naturality {U V : EtaleSite X} (f : U ⟶ V) :
    (c.pullbackTestFunctor).map f ≫ c.testProjection V = c.testProjection U ≫ f :=
  MorphismProperty.Over.Hom.ext (EtaleSite.baseChange_map_projection p f)

private theorem toCoverTest_naturality {U V : EtaleSite X} (f : U ⟶ V) :
    (c.pullbackTestFunctor).map f ≫ c.toCoverTest V = c.toCoverTest U :=
  MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w ((EtaleSite.baseChange p).map f))

private theorem testMap_deck {U V : EtaleSite X} (f : U ⟶ V) (g : G) :
    (c.siteCoverOnTest U).deck g ≫ (c.pullbackTestFunctor).map f =
      (c.pullbackTestFunctor).map f ≫ (c.siteCoverOnTest V).deck g := by
  apply (c.coverTest_isPullback V).hom_ext
  · simp only [Category.assoc, c.toCoverTest_naturality f, siteCoverOnTest,
      GaloisCovering.pullback_deck_fst]
    rw [← Category.assoc, c.toCoverTest_naturality f]
  · have h (T : EtaleSite X) : (c.siteCoverOnTest T).deck g ≫ c.testProjection T =
        c.testProjection T := (c.siteCoverOnTest T).deck_comp g
    rw [Category.assoc, c.testProjection_naturality f, ← Category.assoc, h U,
      Category.assoc, h V]
    exact (c.testProjection_naturality f).symm

variable [Fintype G] {R : Type r} [CommRing R]

/-- Trace from direct image of the étale pullback to the original sheaf. On each test this
is the descended sum of the deck restrictions for the pulled-back covering. -/
def sheafTrace :
    EtaleSite.restriction (ModuleCat.{r} R) c.etale_map ⋙
      EtaleSite.baseChangeDirectImage p (ModuleCat.{r} R) ⟶ 𝟭 _ where
  app F := ⟨{
    app U := ModuleCat.ofHom ((c.siteCoverOnTest U.unop).traceSections F)
    naturality U V f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact ((c.siteCoverOnTest U.unop).traceSections_map F (c.siteCoverOnTest V.unop)
        (c.testProjection_naturality f.unop) (c.testMap_deck f.unop) s).symm }⟩
  naturality F F' a := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact ((c.siteCoverOnTest U.unop).traceSections_naturality F a s).symm

/-- On every étale test the trace after pullback multiplies sections by the degree. -/
theorem sheafTrace_unit_apply (F : Sheaf (etaleTopology X) (ModuleCat.{r} R))
    (U : EtaleSite X)
    (s : F.obj.obj (op U)) :
    (c.sheafTrace.app F).hom.app (op U)
      (((EtaleSite.postcomposeEtaleAdjunction p (ModuleCat.{r} R)
        c.etale_map).unit.app F).hom.app (op U) s) = Fintype.card G • s :=
  (c.siteCoverOnTest U).traceSections_restrict F s

/-- The composite of the adjunction unit and trace is multiplication by the degree. -/
theorem unit_comp_sheafTrace (F : Sheaf (etaleTopology X) (ModuleCat.{r} R)) :
    (EtaleSite.postcomposeEtaleAdjunction p (ModuleCat.{r} R) c.etale_map).unit.app F ≫
      c.sheafTrace.app F = Fintype.card G • 𝟙 F := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact c.sheafTrace_unit_apply F U.unop s

/-- Evaluating the sheaf trace on the identity test agrees with the section trace, using the
projection from the chosen pullback of the cover to the cover itself. -/
theorem sheafTrace_on_identity {S : Type (max u (v + 1) r)} [CommRing S]
    (F : Sheaf (etaleTopology X) (ModuleCat.{max u (v + 1) r} S))
    (s : F.obj.obj (op c.coverTest)) :
    (c.sheafTrace.app F).hom.app (op (etaleSiteTop X))
      (F.obj.map (c.toCoverTest (etaleSiteTop X)).op s) =
        c.traceSections.{u, v, r, z} F s := by
  have h := c.siteCover.traceSections_map F (c.siteCoverOnTest (etaleSiteTop X))
    (c.coverTest_isPullback (etaleSiteTop X)).w
    (fun g => c.siteCover.pullback_deck_fst (c.coverTest_isPullback (etaleSiteTop X)) g) s
  have hId : toBaseTest (etaleSiteTop X) = 𝟙 _ := MorphismProperty.Over.Hom.ext rfl
  rw [hId, op_id, F.obj.map_id] at h
  exact h.symm

end Langlands.Analytic.SaturatedAtlasPresentation.AnalyticGaloisCover
