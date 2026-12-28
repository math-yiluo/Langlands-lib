import Langlands.Endoscopy.CoTempered.RationalAssembledImages

/-! # Conjugate maps under the assembled rational Aubert functor -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Aubert.Twisted SmoothRep
universe g r

namespace OrderedSupportAction
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {E : RationalRealization F H} {D : IndexTwo H} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}

/-- Transport a map on restrictions, with no equivariance required outside
the subgroup. -/
def lift (f : restrictSubgroup H X ⟶ restrictSubgroup H Y) :
    restrictSubgroup H (m.assembled.{g,r}.obj X) ⟶ restrictSubgroup H (m.assembled.{g,r}.obj Y) :=
  dualMap E.aubertFunctor.{g,r} (m.assembledRestriction.app X).symm
    (m.assembledRestriction.app Y).symm f

end OrderedSupportAction

open OrderedSupportAction

/-- On arbitrary ranks the action of the outside representative still
conjugates the images of a conjugate pair of subgroup maps. -/
def OrderedSupportActionStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {E : RationalRealization F H} {D : IndexTwo H} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) {X Y : SmoothRep.{0,g,max (g+1) r} ℂ G}
    (f k : restrictSubgroup H X ⟶ restrictSubgroup H Y),
    (∀ x : X, hom k (X.representation D.ε x) = Y.representation D.ε (hom f x)) →
    ∀ x : m.assembled.{g,r}.obj X,
      hom (lift m k) ((m.assembled.{g,r}.obj X).representation D.ε x) =
        (m.assembled.{g,r}.obj Y).representation D.ε (hom (lift m f) x)

end Langlands.Endoscopy.CoTempered
