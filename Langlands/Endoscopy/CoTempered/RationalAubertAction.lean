import Langlands.Endoscopy.CoTempered.RationalRealization
import Langlands.Representation.Aubert.General.RationalAubertFunctor
import Langlands.Representation.Aubert.General.InertiaInductionCompression
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport

/-! # The connected Aubert functor in a rational chart -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
universe u v uG uH

namespace Langlands.SmoothRep

instance pullbackFunctor_linear {G : Type uG} [Group G] [TopologicalSpace G]
    {H : Type uH} [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) :
    (pullbackFunctor.{uG,uH,v} e).Linear ℂ where
  map_smul f c := by
    apply ObjectProperty.hom_ext
    ext x
    rfl

end Langlands.SmoothRep

namespace Langlands.Endoscopy
open Langlands.Endoscopy.Classification Aubert.General.RationalPointFamily
open scoped CategoryTheory.MonObj

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace Classification.LocalGroup.RationalChart

/-- The endofunctor at the point group of a rational chart. -/
abbrev aubertFunctor (C : RationalChart F) :
    SmoothRep.{0,u,max (u+1) v} ℂ C.X ⥤ SmoothRep.{0,u,max (u+1) v} ℂ C.X :=
  rationalAubertFunctor.{u,v} C.reductive C.i C.ν C.maximal C.generic

/-- The corresponding full finite-length action. -/
abbrev aubertAction (C : RationalChart F) :=
  rationalAubertAction.{u,v} C.reductive C.i C.ν C.maximal C.generic

end Classification.LocalGroup.RationalChart

namespace CoTempered.RationalRealization

variable {G : Type u} [Group G] [TopologicalSpace G] (D : RationalRealization F G)

/-- Pull to the chart, apply Aubert duality and pull back along the inverse. -/
def aubertFunctor : SmoothRep.{0,u,max (u+1) v} ℂ G ⥤ SmoothRep.{0,u,max (u+1) v} ℂ G :=
  SmoothRep.pullbackFunctor D.equiv ⋙ D.chart.aubertFunctor.{u,v} ⋙
    SmoothRep.pullbackFunctor D.equiv.symm

instance aubertFunctor_additive : D.aubertFunctor.{u,v}.Additive := by
  unfold aubertFunctor LocalGroup.RationalChart.aubertFunctor
  infer_instance

instance aubertFunctor_linear : D.aubertFunctor.{u,v}.Linear ℂ := by
  unfold aubertFunctor LocalGroup.RationalChart.aubertFunctor
  infer_instance

theorem aubertFunctor_preservesFiniteLength : SmoothRep.PreservesFiniteLength D.aubertFunctor.{u,v} :=
  (SmoothRep.pullbackFunctor_preservesFiniteLength D.equiv).comp
    ((rationalAubertFunctor_preservesFiniteLength.{u,v} D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic).comp (SmoothRep.pullbackFunctor_preservesFiniteLength D.equiv.symm))

private def transportCounit {A B : Type*} [Category A] [Category B] (e : A ≌ B) (T : B ⥤ B) :
    (e.functor ⋙ T ⋙ e.inverse) ⋙ e.functor ≅ e.functor ⋙ T :=
  Functor.isoWhiskerLeft (e.functor ⋙ T) e.counitIso ≪≫ (e.functor ⋙ T).rightUnitor

/-- Natural compatibility with the chart equivalence on all smooth representations. -/
def aubertFunctorIso :
    D.aubertFunctor.{u,v} ⋙ SmoothRep.pullbackFunctor D.equiv ≅
      SmoothRep.pullbackFunctor D.equiv ⋙ D.chart.aubertFunctor.{u,v} :=
  transportCounit (SmoothRep.pullbackEquivalence D.equiv) D.chart.aubertFunctor.{u,v}

/-- The functor on the concrete full finite-length category. -/
def aubertAction := SmoothRep.finiteLengthAction D.aubertFunctor.{u,v}
  D.aubertFunctor_preservesFiniteLength

instance aubertAction_additive : D.aubertAction.{u,v}.Additive := by
  unfold aubertAction
  infer_instance

instance aubertAction_linear : D.aubertAction.{u,v}.Linear ℂ := by
  unfold aubertAction
  infer_instance

end CoTempered.RationalRealization
end Langlands.Endoscopy
