import Langlands.Endoscopy.ECR.InfinitesimalLength
import Langlands.Endoscopy.ECR.LeviPacket
import Langlands.Endoscopy.ECR.PacketDerivative

/-! # Sign induction from weighted packet operations and infinitesimal support -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter Packet Packet.JordanOrder
open Langlands.LocalFactor CommonClosure Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l g r o
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}
    {R : WeilCatalog C s} {S : Spectrum.{u,v,w,g,r} C}
    {X : SignOccurrence.{u,v,w,i,l,g,r,o} R S}

namespace SignOccurrence

/-- All positive-exponent derivative tests at the blocks of a discrete parameter. -/
structure DerivativeTests (X : SignOccurrence R S) where
  lower : ∀ j, 2 < X.length j → X.PacketDerivative Finset.univ (X.lower j)
  remove : ∀ j, X.length j = 2 → X.PacketDerivative (Finset.univ.erase j) X.length

namespace DerivativeTests
variable (T : X.DerivativeTests)

/-- At least one of the supplied derivatives is nonzero. -/
def Positive : Prop :=
  (∃ j h, (T.lower j h).D (X.old.label X.index) ≠ 0) ∨
  ∃ j h, (T.remove j h).D (X.old.label X.index) ≠ 0

theorem reduced_iff : Reduced X.length X.base X.value ↔ ¬T.Positive := by
  constructor
  · intro hr hp
    rcases hp with ⟨j,hj,hn⟩ | ⟨j,hj,hn⟩
    · have hc := ((T.lower j hj).lower_nonzero_iff hj).mp hn
      obtain ⟨k,hb,hl,hv⟩ := hr.1 j hj
      have he := hc.2 k hb hl
      have hz : X.value j = 0 := by rw [he] at hv; linear_combination hv / 2
      have hs := X.value_sq j
      simp [hz] at hs
    · have he := (T.remove j hj).remove_nonzero_iff.mp hn
      have hv := hr.2 j hj
      rw [he] at hv
      norm_num at hv
  · intro hn
    rcases derivative_or_reduced (a := X.length) (ρ := X.base) X.value_sq with
      ⟨j,hj⟩ | ⟨j,hj,hv⟩ | hr
    · exact (hn (.inl ⟨j,hj.1,((T.lower j hj.1).lower_nonzero_iff hj.1).mpr hj⟩)).elim
    · exact (hn (.inr ⟨j,hj,(T.remove j hj).remove_nonzero_iff.mpr hv⟩)).elim
    · exact hr

end DerivativeTests

/-- Closure and preservation of the residual support are needed only on
members of the target packet with a nonzero derivative coefficient. -/
def PacketDerivative.Closed {keep : Finset X.param.I} {a : X.param.I → ℕ}
    (A : X.PacketDerivative keep a) (next : SignOccurrence R S → Prop) : Prop :=
  ∀ z, A.D (X.old.label X.index) (A.packet.label z) ≠ 0 → next (A.member z)

theorem PacketDerivative.step {keep : Finset X.param.I} {a : X.param.I → ℕ}
    {A : X.PacketDerivative keep a} {next : SignOccurrence R S → Prop}
    (hc : A.Closed next) (hn : A.D (X.old.label X.index) ≠ 0) :
    ∃ Y, next Y ∧ X.Retains Y keep a := by
  obtain ⟨z,hz,_⟩ := A.existsUnique_match hn
  exact ⟨A.member z, hc z (by rw [A.eq_single hz, Finsupp.single_eq_same]; exact one_ne_zero),
    A.retains hz⟩

end SignOccurrence

/-- A family of occurrences with the representation sign formula and a
choice of the residual infinitesimal support. -/
structure TemperedSupport (R : WeilCatalog C s) (S : Spectrum.{u,v,w,g,r} C) where
  allows : SignOccurrence.{u,v,w,i,l,g,r,o} R S → Prop
  rank : ∀ G, S.Irr G → ℕ
  residual : ∀ G, S.Irr G → Multiset (IrreducibleBasis.{l,0} (weilSubgroup F E))
  compatible : ∀ X, allows X → X.Compatible
  sign : ∀ X, allows X → X.data.sign = (-1 : ℂ) ^ X.repRank rank
  splits : ∀ X, allows X → X.SplitsAt rank (residual X.param.group (X.old.label X.index))

namespace TemperedSupport
variable (B : TemperedSupport R S)

def Next (X Y : SignOccurrence R S) : Prop := B.allows Y ∧
  B.residual X.param.group (X.old.label X.index) = B.residual Y.param.group (Y.old.label Y.index)

theorem common {X Y : SignOccurrence R S} (hx : B.allows X) (hy : B.Next X Y) :
    X.CommonCore Y B.rank := by
  have hs := B.splits X hx
  rw [hy.2] at hs
  exact .of_splits hs (B.splits Y hy.1)

end TemperedSupport

/-- The weighted identities come with packet data in both directions. The
last hypothesis detects positive rank on the discrete locus by a derivative. -/
structure TemperedSystem (R : WeilCatalog C s) (S : Spectrum.{u,v,w,g,r} C)
    extends TemperedSupport.{u,v,w,i,l,g,r,o} R S where
  paired : ∀ X, allows X → X.param.bad ≠ 0 →
    ∃ A : X.LeviPacket Finset.univ, ∀ z, A.Occurs z → toTemperedSupport.Next X (A.member z)
  repeated : ∀ X, allows X → X.param.bad = 0 → ∀ j k, j ≠ k → X.param.block j = X.param.block k →
    ∃ A : X.LeviPacket ((Finset.univ.erase j).erase k),
      ∀ z, A.Occurs z → toTemperedSupport.Next X (A.member z)
  tests : ∀ X, allows X → X.Discrete → X.DerivativeTests
  lower : ∀ X hx hd j hj, ((tests X hx hd).lower j hj).Closed (toTemperedSupport.Next X)
  remove : ∀ X hx hd j hj, ((tests X hx hd).remove j hj).Closed (toTemperedSupport.Next X)
  detect : ∀ X hx hd, 0 < X.repRank rank → (tests X hx hd).Positive

namespace TemperedSystem
variable (H : TemperedSystem R S)

/-- Construct all the numerical induction steps from the packet identities. -/
def family : DerivativeFamily R S where
  allows := H.allows
  rank := H.rank
  compatible := H.compatible
  sign := H.sign
  paired X hx hb := by
    obtain ⟨A,h⟩ := H.paired X hx hb
    obtain ⟨z,hz,_⟩ := A.unique
    have hy := h z hz
    have hr := A.retains hz
    exact ⟨A.member z,hy.1,hr,(H.common hx hy).paired hr⟩
  repeated X hx hb j k hn he := by
    obtain ⟨A,h⟩ := H.repeated X hx hb j k hn he
    obtain ⟨z,hz,_⟩ := A.unique
    have hy := h z hz
    have hr := A.retains hz
    exact ⟨A.member z,hy.1,hr,(H.common hx hy).repeated hr hb hn he⟩
  lower X hx hd j hj := by
    have hn := (((H.tests X hx hd).lower j hj.1).lower_nonzero_iff hj.1).mpr hj
    obtain ⟨Y,hy,hr⟩ := SignOccurrence.PacketDerivative.step (H.lower X hx hd j hj.1) hn
    exact ⟨Y,hy.1,hr,(H.common hx hy).lower hr hd.1 hj.1⟩
  remove X hx hd j hj hv := by
    have hn := ((H.tests X hx hd).remove j hj).remove_nonzero_iff.mpr hv
    obtain ⟨Y,hy,hr⟩ := SignOccurrence.PacketDerivative.step (H.remove X hx hd j hj) hn
    exact ⟨Y,hy.1,hr,(H.common hx hy).remove hr hd.1 hj⟩
  terminal X hx hd hr := Nat.eq_zero_of_not_pos fun hp =>
    (H.tests X hx hd).reduced_iff.mp hr (H.detect X hx hd hp)

theorem star (hx : H.allows X) :
    X.old.pairing X.index (X.param.family.centralRelations.mkQ X.param.sArthur) =
      R.sign X.param.blocks * X.sign (X.old.label X.index) := H.family.star hx

/-- Zero rank is equivalent to discreteness with the predecessor and
initial character conditions. -/
theorem rank_zero_iff (hx : H.allows X) : X.repRank H.rank = 0 ↔
    X.Discrete ∧ Reduced X.length X.base X.value := by
  refine ⟨fun hz => ?_, fun h => H.family.terminal X hx h.1 h.2⟩
  change X.repRank H.family.rank = 0 at hz
  have hb : X.param.bad = 0 := by
    by_contra hn
    obtain ⟨Y,_,_,he⟩ := H.family.paired X hx hn
    have hp : 0 < (X.param.bad.bind R.classes).card := X.paired_pos hn
    omega
  have hd : X.Discrete := by
    refine ⟨hb,fun j k he hl => ?_⟩
    by_contra hn
    obtain ⟨Y,_,_,hr⟩ := H.family.repeated X hx hb j k hn ((H.compatible X hx).2 j k he hl)
    have hp := X.length_pos j
    omega
  refine ⟨hd,?_⟩
  rcases derivative_or_reduced (a := X.length) (ρ := X.base) X.value_sq with
    ⟨j,hj⟩ | ⟨j,hj,hv⟩ | hr
  · obtain ⟨Y,_,_,he⟩ := H.family.lower X hx hd j hj
    omega
  · obtain ⟨Y,_,_,he⟩ := H.family.remove X hx hd j hj hv
    omega
  · exact hr

theorem rank_zero_iff_chains (hx : H.allows X) :
    X.repRank H.rank = 0 ↔ X.Discrete ∧ X.Chains := by
  rw [H.rank_zero_iff hx]
  exact ⟨fun h => ⟨h.1,h.2.chains h.1.2 X.length_pos (H.compatible X hx).parity X.value_sq⟩,
    fun h => ⟨h.1,reduced_of_chains h.2 X.value_sq⟩⟩

theorem pos_iff (hx : H.allows X) (hd : X.Discrete) :
    0 < X.repRank H.rank ↔ (H.tests X hx hd).Positive := by
  refine ⟨H.detect X hx hd,fun hp => Nat.pos_of_ne_zero fun hz => ?_⟩
  exact (H.tests X hx hd).reduced_iff.mp ((H.rank_zero_iff hx).mp hz).2 hp

end TemperedSystem
end Langlands.Endoscopy.ECR
