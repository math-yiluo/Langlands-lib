import Langlands.Endoscopy.Classification.PacketDetermination
import Langlands.Endoscopy.Classification.LocalIndependenceProof
import Langlands.Endoscopy.Classification.LocalAubertProof

/-! # Recovering simultaneous occurrence multiplicities by character inversion -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet
open scoped Classical

universe u v w i g r o

namespace PacketDetermination
variable {I A : Type*} [AddCommGroup A] (P Q : PairedPacket I A)

/-- A mark records both the class and the component character of a single occurrence. -/
def mark (j : P.Occ) : I × AddChar A ℂ := (P.label j, P.pairing j)

/-- In the formal sum of basis vectors of the labels, the coefficient over the
character `z.2`, evaluated at the class `z.1`, counts the occurrences with mark `z`. -/
theorem coefficient_mark (z : I × AddChar A ℂ) :
    P.coefficient (fun j => Finsupp.single (P.label j) (1 : ℂ)) z.2 z.1 =
      (Fintype.card {j // mark P j = z} : ℂ) := by
  rw [PairedPacket.coefficient, Finsupp.finsetSum_apply, Fintype.card_subtype,
    ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases z with ⟨π,χ⟩
  by_cases hp : P.pairing j = χ <;> by_cases hl : P.label j = π <;>
    simp [mark, hp, hl]

/-- Identity branching detects the entire multiset of marks. -/
theorem matches_of_branching [Finite A] (h : P.Branching Q (AddMonoidHom.id A)
    (fun π => Finsupp.single π 1)) : P.Matches Q (Equiv.refl _) (AddEquiv.refl _) := by
  have hc (z : I × AddChar A ℂ) : Fintype.card {j // mark P j = z} =
      Fintype.card {j // mark Q j = z} := by
    apply Nat.cast_injective (R := ℂ)
    rw [← coefficient_mark P z, ← coefficient_mark Q z]
    exact congrArg (fun t : I →₀ ℂ => t z.1) (PairedPacket.WeightedIdentity.coefficients h z.2)
  let e := fun z => Fintype.equivOfCardEq (hc z)
  refine ⟨Equiv.ofFiberEquiv e, fun j => ?_, fun j a => ?_⟩
  · exact congrArg Prod.fst (Equiv.ofFiberEquiv_map e j)
  · exact congrArg (fun z : I × AddChar A ℂ => z.2 a) (Equiv.ofFiberEquiv_map e j)

end PacketDetermination

open PacketDetermination in
/-- Normalized distributions on all tests, or on the tests with the ECR2 support
together with the even orthogonal twist comparison, determine a packet at a key up to
a renumbering of occurrences preserving labels and component characters. -/
theorem packetDetermination : PacketDeterminationStatement.{u,v,w,i,g,r,o} := by
  intro W _ _ K B x P Q
  dsimp only
  have hli := localIndependence.2 B x
  have hrev (h : P.Matches Q (Equiv.refl _) (AddEquiv.refl _)) (s) (f) :=
    (PacketTable.distribution_of_matches (B := B) (P := B.P x) h s f).symm
  have shift (s) (f) (e : B.S.distribution (B.P x) P (s + (B.P x).sArthur) f =
      B.S.distribution (B.P x) Q (s + (B.P x).sArthur) f) :
      B.S.weightedValue P (fun π => Finsupp.single π 1) ((B.P x).family.centralRelations.mkQ s) f =
      ∑ j, Q.pairing j ((B.P x).family.centralRelations.mkQ s) *
        B.S.theta (B.P x).group (Q.label j) f := by
    rw [B.S.weightedValue_single, ← B.S.distribution_shift P, ← B.S.distribution_shift Q, e]
  refine ⟨⟨?_, hrev⟩, fun ht => ⟨?_, fun h s f _ => hrev h s f⟩⟩
  · intro h
    apply matches_of_branching P Q
    apply (B.S.branching_iff _ _ _ _ hli).mpr
    intro b f
    obtain ⟨s, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective b
    exact shift s f (h _ _)
  · intro h
    have hs : B.S.SupportedIdentity P Q id (fun π => Finsupp.single π 1) := by
      intro s f hf
      exact shift s f (h _ _ ((B.S.support_shift (B.P x) s f).mpr hf))
    exact matches_of_branching P Q (hs.branching (fun e => (ht e).some) (fun _ => rfl) hli
      (AddMonoidHom.id _) (fun _ => rfl))

end Langlands.Endoscopy.Classification
