import Langlands.Endoscopy.CoTempered.InitialComponentInduction

/-! # A dense family for parabolics contained in the identity subgroup -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted InitialComponentInduction
open scoped CategoryTheory.MonObj
universe u v
attribute [local instance] LocalGroup.identity_locallyCompactSpace

/-- The dense twist comparison in the interior Levi case follows from the rational
opposite chart for any irreducible admissible coefficient. -/
def InitialComponentGenericStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : LocalGroup.{u}} [NonarchimedeanGroup L.X] [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup} (_D : IndexTwo L.identity.toSubgroup)
    {M : Subgroup L.X} {R Q : IndexTwo.Parabolic L.identity M},
    E.OppositeChart R Q → M ≤ L.identity.toSubgroup →
    ∀ A : SmoothRep.{0,u,max (u+1) v} ℂ M, A.IsIrreducible → A.IsAdmissible → Generic.{u,v} R Q A

end Langlands.Endoscopy.CoTempered
