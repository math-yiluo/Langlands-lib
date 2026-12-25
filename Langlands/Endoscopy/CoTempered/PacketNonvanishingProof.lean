import Langlands.Endoscopy.CoTempered.MixedKeyNonvanishing
import Langlands.Endoscopy.ECR.SupportedBranching

/-! # Proof of `PacketNonvanishingStatement` -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy Packet
open scoped Classical
universe u v w i g r o

namespace PacketNonvanishingProof

/-- A character of an additive group with values in `ℂ` takes no value `0`. -/
theorem addChar_ne_zero {M : Type*} [AddGroup M] (χ : AddChar M ℂ) (m : M) : χ m ≠ 0 := by
  intro h
  have h1 := AddChar.map_add_eq_mul χ m (-m)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h1
  exact one_ne_zero h1

/-- The component index (`1`, or `2` for the even orthogonal kind) is nonzero in `ℂ`. -/
theorem index_ne_zero (κ : ECR.Kind) : ((κ.index : ℕ) : ℂ) ≠ 0 := by
  cases κ <;> simp [ECR.Kind.index]

/-- The parity character is `-1` at the nontrivial element of `ZMod 2`. -/
theorem parity_one : parityCharacter (1 : ZMod 2) = -1 := by
  simp [parityCharacter]

end PacketNonvanishingProof

open PacketNonvanishingProof in
/-- `PacketNonvanishingStatement`: the packet sum of ECR1 is nonzero on some test supported
on the identity component. -/
theorem packetNonvanishing : PacketNonvanishingStatement.{u,v,w,i,g,r,o} := by
  intro C S P L hi hm hn he
  by_contra hcon
  push Not at hcon
  -- The coefficients of the packet sum.
  let c : L.Occ → ℂ := fun j => L.pairing j (P.family.centralRelations.mkQ (0 + P.sArthur))
  have hc0 : ∀ j, c j ≠ 0 := fun j => addChar_ne_zero _ _
  let T : S.Test P.group → ℂ := fun f => ∑ j, c j * S.theta P.group (L.label j) f
  -- The sum vanishes on connected tests.
  have hconn : ∀ f : S.ConnectedTest P.group, T f.val = 0 := by
    intro f
    have h := hcon f
    unfold ECR.Spectrum.connectedValue ECR.Spectrum.distribution at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (index_ne_zero _))
  -- The sum vanishes on all tests.
  have hall : ∀ f : S.Test P.group, T f = 0 := by
    intro f
    by_cases hk : C.kind P.group = .evenO
    · obtain ⟨hT, d, ⟨a⟩⟩ := he hk
      obtain ⟨f₀, f₁, h₀, h₁, hadd⟩ := hT.split 0 f
      have h₁' : S.OnComponent 1 f₁ := by simpa using h₁
      have e₀ : T f₀ = 0 := by
        refine hconn ⟨f₀, fun x hx => h₀ x ?_⟩
        simp [ECR.Spectrum.component, hx]
      have e₁ : T f₁ = 0 := by
        have hperm : T f₁ = ∑ j, c (a.perm j) * S.theta P.group (L.label (a.perm j)) f₁ :=
          (Equiv.sum_comp a.perm (fun j => c j * S.theta P.group (L.label j) f₁)).symm
        have hcoef : ∀ j, c (a.perm j) = c j := by
          intro j
          change L.pairing (a.perm j) _ = L.pairing j _
          rw [a.weight j, zero_add, P.det_sArthur, AddChar.map_zero_eq_one, one_mul]
        have hneg : T f₁ = -T f₁ := by
          calc T f₁ = ∑ j, c (a.perm j) * S.theta P.group (L.label (a.perm j)) f₁ := hperm
            _ = ∑ j, c j * (parityCharacter 1 * S.theta P.group (L.label j) f₁) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hcoef j, a.label j, d.trace _ 1 f₁ h₁']
            _ = -T f₁ := by
              simp only [parity_one, neg_one_mul, mul_neg, Finset.sum_neg_distrib, T]
        have h2 : (2 : ℂ) * T f₁ = 0 := by linear_combination hneg
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      calc T f = T f₀ + T f₁ := by
            simp only [T, hadd, mul_add, Finset.sum_add_distrib]
        _ = 0 := by rw [e₀, e₁, add_zero]
    · exact hconn ⟨f, fun x hx => absurd (S.connected _ hk x) hx⟩
  -- Linear independence of the characters of the members.
  have hli : LinearIndependent ℂ (fun j => S.theta P.group (L.label j)) := hi.comp L.label hm
  have hsum : ∑ j, c j • S.theta P.group (L.label j) = 0 := by
    funext f
    simpa [Finset.sum_apply, smul_eq_mul] using hall f
  obtain ⟨j⟩ := hn
  exact hc0 j (Fintype.linearIndependent_iff.mp hli c hsum j)

end Langlands.Endoscopy.CoTempered
