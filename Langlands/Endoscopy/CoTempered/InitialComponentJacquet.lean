import Langlands.Endoscopy.CoTempered.RationalMatchedMate
import Langlands.Endoscopy.CoTempered.RationalAssembledInside

/-! # Opposite Jacquet comparison in the two positions of an index-two Levi -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Aubert.Twisted Aubert.General
universe u v

/-- Transfer the actual normalized Jacquet object to the opposite parabolic.
For a Levi meeting the other component at the chosen involution, the ambient
image carries the exterior sign before taking the Jacquet quotient. -/
def InitialComponentJacquetStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {K : OpenSubgroup G} {M : Subgroup G} [LocallyCompactSpace K.toSubgroup]
    [NonarchimedeanGroup K.toSubgroup] {E : RationalRealization F K.toSubgroup}
    {R Q : IndexTwo.Parabolic K M} (P : E.OppositeChart R Q)
    {D : IndexTwo K.toSubgroup} {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family),
    IsUnimodularModulus R.U R.closed → IsUnimodularModulus Q.U Q.closed →
    ∀ X : SmoothRep.{0,u,max (u+1) v} ℂ G, X.HasFiniteLength →
    let J := jacquetFunctor.{u,max (u+1) v} R.dec R.closed
    let L := jacquetFunctor.{u,max (u+1) v} Q.dec Q.closed
    let Y := m.assembled.{u,v}.obj X
    (∀ hM : M ≤ K.toSubgroup, (J.obj X).HasFiniteLength → (L.obj Y).HasFiniteLength →
      Nonempty (L.obj Y ≅ (P.insideLevi hM).aubertFunctor.{u,v}.obj (J.obj X))) ∧
    (∀ [LocallyCompactSpace (K.toSubgroup.subgroupOf M)] [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
        (hε : D.ε ∈ M) {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots}
        (l : P.pairLevi.Matches W.family),
      let T := D.signTwist (orientationSign C.action.a P.exterior) C.isOpen
      (L.obj X).HasFiniteLength → (J.obj (T.obj Y)).HasFiniteLength →
      Nonempty (J.obj (T.obj Y) ≅ l.assembled.{u,v}.obj (L.obj X)))

end Langlands.Endoscopy.CoTempered
