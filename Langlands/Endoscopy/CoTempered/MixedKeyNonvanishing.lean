import Langlands.Endoscopy.CoTempered.MixedComparisonPair
import Langlands.Endoscopy.CoTempered.MixedFactorSign
import Langlands.Endoscopy.Classification.LocalIndependenceProof
import Langlands.Endoscopy.Classification.LocalAubertReference
import Langlands.Endoscopy.Classification.ResidualTwists

/-! # Nonvanishing of the packet sums at the positive keys -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet PacketTable
open MixedComparisonKeys
open scoped Classical
universe u v w i g r o t k a uE uX

/-- For a multiplicity-free nonempty packet `L` of a parameter `P` whose irreducible
characters are linearly independent, the sum `S.connectedValue P L` (the packet sum of
ECR1, weighted by the characters of the occurrences at `s_ψ`) is not zero on some test
supported on the identity component. For the even orthogonal group the hypotheses also
give the restriction of tests to the two components and a determinant twist acting on
the packet. -/
def PacketNonvanishingStatement : Prop :=
  ∀ {C : ECR.Catalog.{u,v,w}} (S : ECR.Spectrum.{u,v,w,g,r} C) (P : ECR.Parameter.{u,v,w,i} C)
    (L : S.PacketAt.{u,v,w,i,g,r,o} P),
    LinearIndependent ℂ (S.theta P.group) → L.MultiplicityFree → Nonempty L.Occ →
    (C.kind P.group = .evenO →
      S.ComponentTests P.group ∧ ∃ d : S.DetTwist P.group, Nonempty (d.PacketAction L)) →
    ∃ f : S.ConnectedTest P.group, S.connectedValue P L f ≠ 0

namespace MixedKeyNonvanishing

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}

/-- A packet whose pairing is a bijection onto the characters has an occurrence. -/
theorem nonempty_occ {x : Key K} (h : B.PairingBijection x) : Nonempty (B.packet x).Occ :=
  ⟨(h.2 1).choose⟩

/-- If every test on the identity component at `b` has a principal matching partner and
the packet sum at `b` is not zero on one of them, then `MixedFactorSign.Nonvanishing D b`
holds. -/
theorem nonvanishing_of_onto {b : Key K}
    (onto : ∀ t : B.S.ConnectedTest (B.P b).group, ∃ f, (D.L b).matching (D.L b).principal f t)
    (h : ∃ t : B.S.ConnectedTest (B.P b).group, B.S.connectedValue (B.P b) (B.packet b) t ≠ 0) :
    MixedFactorSign.Nonvanishing D b := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨f, hf⟩ := onto t
  exact ⟨f, t, hf, ht⟩

/-- A key change from `a` to `b` turns principal matching partners at `a` of the tests
equal to those at `b` into principal matching partners at `b`. -/
theorem onto_of_keyChange (hT : TransportMatchingStatement.{t,v,k,i,g,r,o,a,uE,uX})
    {ℓ : ℕ} [Fact ℓ.Prime] {Q : PadicField.{uE} ℓ} {H : Q.TopologicalData}
    {a b : Key K} {β : ℂ} (X : KeyChange.{g,r,i,o,t,v,k,a,uE,uX} D H a b β)
    (onto : ∀ t' : B.S.ConnectedTest (B.P b).group,
      ∃ f, ∃ t : B.S.ConnectedTest (B.P a).group,
        HEq t t' ∧ (D.L a).matching (D.L a).principal f t) :
    ∀ t' : B.S.ConnectedTest (B.P b).group, ∃ f', (D.L b).matching (D.L b).principal f' t' := by
  intro t'
  obtain ⟨f, t, ht, hm⟩ := onto t'
  obtain ⟨f', hf', -⟩ := KeyChange.key hT X f t t' ht hm
  exact ⟨f', hf'⟩

/-- The matching hypothesis of `MixedAmbientComparisonStatement` at the labels `s` of `y`
and `s'` of `x`: every test on the identity component at the positive key of `x` at `s'`
is equal to a test at the positive key of `y` at `s` with a principal matching partner. -/
theorem onto_pos {y x : Key K} {s : A (B.P y).I} {s' : A (B.P x).I}
    (hp : (D.E x s').split.pos.param.group = (D.E y s).split.pos.param.group)
    (matching : ∀ t : B.S.ConnectedTest (D.choice x s').pos.factor.param.group, ∃ f,
      (D.L (D.choice y s).pos.key).matching (D.L (D.choice y s).pos.key).principal f
        ((D.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest hp) t))) :
    ∀ t' : B.S.ConnectedTest (B.P (D.choice x s').pos.key).group,
      ∃ f, ∃ t : B.S.ConnectedTest (B.P (D.choice y s).pos.key).group,
        HEq t t' ∧ (D.L (D.choice y s).pos.key).matching (D.L (D.choice y s).pos.key).principal f t := by
  intro t'
  have e : (B.P (D.choice x s').pos.key).group = (D.choice x s').pos.factor.param.group :=
    congrArg ECR.Parameter.group (D.choice x s').pos.eq
  obtain ⟨f, hf⟩ := matching (cast (congrArg B.S.ConnectedTest e) t')
  refine ⟨f, _, ?_, hf⟩
  exact (atKey_heq _ rfl _).trans ((cast_heq _ _).trans (cast_heq _ _))

/-- The nonvanishing input at the positive key of `x` at `s'`, from
`PacketNonvanishingStatement`, a key change from the positive key of `y` at `s` and the
matching hypothesis at `s`. Character independence and the restriction of tests to
components hold at every key (`localIndependence`, `PacketTable.splitComponentTests`). -/
theorem nonvanishing_pos (hN : PacketNonvanishingStatement.{t,v,k,i,g,max g (r+1),o})
    (hT : TransportMatchingStatement.{t,v,k,i,g,r,o,a,uE,uX})
    {ℓ : ℕ} [Fact ℓ.Prime] {Q : PadicField.{uE} ℓ} {H : Q.TopologicalData}
    {y x : Key K} {s : A (B.P y).I} {s' : A (B.P x).I} {β : ℂ}
    (X : KeyChange.{g,r,i,o,t,v,k,a,uE,uX} D H (D.choice y s).pos.key (D.choice x s').pos.key β)
    (hp : (D.E x s').split.pos.param.group = (D.E y s).split.pos.param.group)
    (matching : ∀ t : B.S.ConnectedTest (D.choice x s').pos.factor.param.group, ∃ f,
      (D.L (D.choice y s).pos.key).matching (D.L (D.choice y s).pos.key).principal f
        ((D.choice y s).pos.atKey rfl (cast (congrArg B.S.ConnectedTest hp) t)))
    (hm : (B.packet (D.choice x s').pos.key).MultiplicityFree)
    (hn : Nonempty (B.packet (D.choice x s').pos.key).Occ)
    (hd : B.HasDetAction (D.choice x s').pos.key) :
    MixedFactorSign.Nonvanishing D (D.choice x s').pos.key :=
  nonvanishing_of_onto (onto_of_keyChange hT X (onto_pos hp matching))
    (hN B.S (B.P _) (B.packet _) (localIndependence.2 B _) hm hn
      (fun he => ⟨B.splitComponentTests _, hd he⟩))

end MixedKeyNonvanishing

end Langlands.Endoscopy.CoTempered
