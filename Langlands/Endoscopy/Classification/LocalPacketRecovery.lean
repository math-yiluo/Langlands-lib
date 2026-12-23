import Langlands.Endoscopy.ECR.SmallComparison

/-! # Recovery of multiplicity-free paired packets from supported tests -/

noncomputable section
namespace Langlands.Endoscopy
open scoped Classical

namespace Packet.PairedPacket
variable {I A : Type*} [AddCommGroup A] (P : PairedPacket I A) (Q : PairedPacket I A)

private theorem label_of_packetVector (hp : P.MultiplicityFree)
    (eq : P.packetVector 0 = Q.packetVector 0) (i : P.Occ) :
    ∃ j, Q.label j = P.label i := by
  by_contra! hn
  have h := P.packetVector_label hp 0 i
  rw [eq, packetVector, Finsupp.finsetSum_apply, Finset.sum_eq_zero] at h
  · exact (AddChar.val_isUnit _ _).ne_zero h.symm
  · intro j _
    simp [hn j]

/-- At zero the vector determines the labels. On those labels the other
vectors give every value of the pairing. -/
theorem matches_of_packetVector (hp : P.MultiplicityFree) (hq : Q.MultiplicityFree)
    (eq : ∀ a, P.packetVector a = Q.packetVector a) :
    P.Matches Q (Equiv.refl _) (AddEquiv.refl _) := by
  choose f hf using P.label_of_packetVector Q hp (eq 0)
  choose g hg using Q.label_of_packetVector P hq (eq 0).symm
  let e : P.Occ ≃ Q.Occ :=
    ⟨f, g, fun i => hp ((hg _).trans (hf i)), fun j => hq ((hf _).trans (hg j))⟩
  refine ⟨e, hf, ?_⟩
  intro i a
  change Q.pairing (f i) a = P.pairing i a
  rw [← Q.packetVector_label hq, hf, ← eq, P.packetVector_label hp]

end Packet.PairedPacket

namespace ECR.Spectrum
open Packet
universe u v w i g r
variable {C : Catalog.{u,v,w}} (S : Spectrum.{u,v,w,g,r} C) {P : Parameter.{u,v,w,i} C}
    (L : S.PacketAt P) (M : S.PacketAt P)

/-- On the full even orthogonal group both packets carry a compatible
determinant action, and tests can be split into their two components. -/
def RecoveryComponents : Prop :=
  C.kind P.group = .evenO → S.ComponentTests P.group ∧
    (∃ d : S.DetTwist P.group, Nonempty (d.PacketAction L)) ∧
    ∃ d : S.DetTwist P.group, Nonempty (d.PacketAction M)

/-- Recover formal sums before using any multiplicity condition. -/
theorem packetVector_eq_of_supported (hi : LinearIndependent ℂ (S.theta P.group))
    (hc : S.RecoveryComponents L M)
    (h : ∀ s f, S.Support P s f → S.distribution P L s f = S.distribution P M s f)
    (b : P.family.Full) : L.packetVector b = M.packetVector b := by
  obtain ⟨x, rfl⟩ := P.family.centralRelations.mkQ_surjective b
  have tests : S.SourceTests M x (L.packetVector (P.family.centralRelations.mkQ x)) := by
    constructor
    · intro f hf
      rw [← h _ f hf, S.distribution_shift, PairedPacket.packetVector,
        ← S.weightedValue_eq L (fun π => Finsupp.single π 1), S.weightedValue_single]
    · intro he f hf
      obtain ⟨d, ⟨a⟩⟩ := (hc he).2.1
      rw [PairedPacket.packetVector, ← S.weightedValue_eq L (fun π => Finsupp.single π 1)]
      exact a.vanish d.commutes_single x hf
  exact tests.eq_packet hi fun he => ⟨(hc he).1, (hc he).2.2⟩

/-- Generating tests may depend on the component class. The span is taken
after evaluation on irreducible characters. -/
def SpansSupport (P : Parameter C) (T : A P.I → S.Test P.group → Prop) : Prop :=
  ∀ s f, S.Support P s f → (fun π => S.theta P.group π f) ∈
    Submodule.span ℂ ((fun t π => S.theta P.group π t) '' {t | T s t})

private def distributionForm (s : A P.I) : (S.Irr P.group → ℂ) →ₗ[ℂ] ℂ where
  toFun v := (↑(C.kind P.group).index : ℂ)⁻¹ *
    ∑ j, L.pairing j (P.family.centralRelations.mkQ (s + P.sArthur)) * v (L.label j)
  map_add' := by intros; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm c]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm]

/-- It suffices to compare distributions on generating tests for each
class, even if transfer identities are available only on these tests. -/
theorem matches_of_spanning {T : A P.I → S.Test P.group → Prop}
    (hl : L.MultiplicityFree) (hm : M.MultiplicityFree)
    (hi : LinearIndependent ℂ (S.theta P.group)) (hc : S.RecoveryComponents L M)
    (span : S.SpansSupport P T)
    (eq : ∀ s f, T s f → S.distribution P L s f = S.distribution P M s f) :
    L.Matches M (Equiv.refl _) (AddEquiv.refl _) := by
  apply L.matches_of_packetVector M hl hm
  apply S.packetVector_eq_of_supported L M hi hc
  intro s f hf
  exact LinearMap.eqOn_span (f := S.distributionForm L s) (g := S.distributionForm M s)
    (by rintro _ ⟨t, ht, rfl⟩; exact eq s t ht) (span s f hf)

end ECR.Spectrum
end Langlands.Endoscopy
