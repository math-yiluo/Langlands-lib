import Langlands.Endoscopy.CoTempered.RationalAssembledIso

/-! # Intertwiners under the assembled full-group action -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Aubert.Twisted
universe u v

/-- Full faithfulness on finite-length representations, allowing arbitrary mixtures
of ranks on the distinguished subgroup. -/
def InitialComponentMapsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G} [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {E : RationalRealization F H} {D : IndexTwo H}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    (X Y : SmoothRep.{0,u,max (u+1) v} ℂ G), X.HasFiniteLength → Y.HasFiniteLength →
      Function.Bijective (m.assembled.{u,v}.map (X := X) (Y := Y))

end Langlands.Endoscopy.CoTempered
