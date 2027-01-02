import Langlands.Endoscopy.CoTempered.RationalFullOpposite

/-! # Topology of the full parabolics in a rational opposite chart -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.Twisted Aubert.General
open scoped CategoryTheory.MonObj
universe u

/-- The two full quotients are compact, both parabolics are closed and the
common Levi carries continuous projections from the two parabolics. -/
def InitialComponentTopologyStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : OpenSubgroup G} {E : RationalRealization F K.toSubgroup}
    (_D : IndexTwo K.toSubgroup) {M : Subgroup G} {R Q : IndexTwo.Parabolic K M},
    E.OppositeChart R Q →
    CompactSpace (Induction.LeftQuotient R.P) ∧ CompactSpace (Induction.LeftQuotient Q.P) ∧
    IsClosed (R.P : Set G) ∧ IsClosed (Q.P : Set G) ∧
    Continuous R.dec.projection ∧ Continuous Q.dec.projection

end Langlands.Endoscopy.CoTempered
