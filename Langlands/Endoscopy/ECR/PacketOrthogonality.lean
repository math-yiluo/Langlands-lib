import Langlands.Endoscopy.Packet.DerivativeFourier
import Langlands.Endoscopy.Classification.LocalPackets

/-! # The elliptic row at the identity and packet characters -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.ECR
open Packet

variable {I B : Type*} [AddCommGroup B] [Finite B] (P : PairedPacket I B)

/-- The identity column of the Gram matrix, after clearing the parameter orbit weight. -/
def RegularRow (w : P.Occ → ℕ) : Prop :=
  ∀ b, ∑ i, P.pairing i b * (w i : ℂ) = if b = 0 then (Nat.card B : ℂ) else 0

namespace RegularRow
variable {P} {w : P.Occ → ℕ}

/-- Fourier extraction retains every occurrence of a character. -/
theorem fiber (h : RegularRow P w) (χ : AddChar B ℂ) :
    ∑ i ∈ Finset.univ.filter (fun i => P.pairing i = χ), w i = 1 := by
  let := Fintype.ofFinite B
  have hn : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ hn
  calc
    _ = ∑ b, χ (-b) * ∑ i, P.pairing i b * (w i : ℂ) := by
      simp only [Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have he (b : B) : χ (-b) * (P.pairing i b * w i) = (P.pairing i - χ) b * w i := by
        rw [← mul_assoc, AddChar.sub_apply, mul_comm (χ (-b))]
      simp only [he, ← Finset.sum_mul, AddChar.sum_eq_ite, sub_eq_zero]
      split_ifs <;> simp
    _ = _ := by
      unfold RegularRow at h
      simp [h, Nat.card_eq_fintype_card]

/-- A positive integral weight forces both a bijection and unit weights. -/
theorem unique (h : RegularRow P w) (hw : ∀ i, 0 < w i) :
    Function.Bijective P.pairing ∧ ∀ i, w i = 1 := by
  have one (χ : AddChar B ℂ) :
      (Finset.univ.filter fun i => P.pairing i = χ).card = 1 := by
    let s := Finset.univ.filter fun i => P.pairing i = χ
    have hs : ∑ i ∈ s, w i = 1 := h.fiber χ
    apply le_antisymm
    · calc
        s.card = ∑ _i ∈ s, 1 := by simp
        _ ≤ ∑ i ∈ s, w i := Finset.sum_le_sum fun i _ => hw i
        _ = 1 := hs
    · by_contra! he
      have : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he))
      simp [this] at hs
  have inj : Function.Injective P.pairing := by
    intro i j hij
    apply Finset.card_le_one.mp (one (P.pairing j)).le <;> simp [hij]
  refine ⟨⟨inj, fun χ => ?_⟩, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [one χ]; exact Nat.one_pos)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · simpa [Finset.sum_filter, inj.eq_iff] using h.fiber (P.pairing i)

end RegularRow

/-- In the absence of orbit weights, the regular character detects a perfect pairing. -/
theorem pairing_of_regular (h : ∀ b, ∑ i, P.pairing i b =
    if b = 0 then (Nat.card B : ℂ) else 0) : Function.Bijective P.pairing := by
  have hr : RegularRow P (fun _ => 1) := by intro b; simpa using h b
  exact (hr.unique (fun _ => Nat.one_pos)).1

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The packet expansion of an elliptic transfer. -/
def ellipticRow (θ : I → V) (b : B) : V := ∑ i, P.pairing i b • θ (P.label i)

/-- Elliptic inner products on a multiplicity-free packet. The first slot is
conjugate linear. The divisibility assumption is the orbit integrality input
for an occurrence with coefficient one in its own character projection. -/
structure EllipticRows (V : Type*) [AddCommGroup V] [Module ℂ V] where
  θ : I → V
  form : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ
  param : ℕ
  pos : 0 < param
  orbit : I → ℕ
  integral : ∀ i, orbit (P.label i) ∣ param
  mf : P.MultiplicityFree
  basis : ∀ i j, form (θ (P.label i)) (θ (P.label j)) =
    if P.label i = P.label j then (orbit (P.label i) : ℂ)⁻¹ else 0
  orthogonal : ∀ b, (param : ℂ) * form (ellipticRow P θ 0) (ellipticRow P θ b) =
    if b = 0 then (Nat.card B : ℂ) else 0

namespace EllipticRows
variable {P} (E : EllipticRows P V)

omit [Finite B] in
/-- Pairing with the identity row reads the reciprocal orbit size. -/
theorem at_zero (i : P.Occ) :
    E.form (ellipticRow P E.θ 0) (E.θ (P.label i)) = (E.orbit (P.label i) : ℂ)⁻¹ := by
  simp only [ellipticRow, AddChar.map_zero_eq_one, one_smul, map_sum, LinearMap.sum_apply]
  rw [Fintype.sum_eq_single i]
  · simp [E.basis]
  · intro j hji
    rw [E.basis, ite_eq_right (fun h => hji (E.mf h))]

omit [Finite B] in
/-- Orthogonality with just the identity row suffices. -/
theorem regular : RegularRow P (fun i => E.param / E.orbit (P.label i)) := by
  intro b
  refine Eq.trans ?_ (E.orthogonal b)
  conv_rhs => arg 2; arg 2; unfold ellipticRow
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, E.at_zero, Nat.cast_div (E.integral i)
    (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos (E.integral i) E.pos).ne'), div_eq_mul_inv]
  ac_rfl

/-- The packet has the full dual as its labels, and all the representation
orbits occurring in it have the parameter orbit size. -/
theorem pairing : Function.Bijective P.pairing ∧ ∀ i, E.orbit (P.label i) = E.param := by
  have hp (i) : 0 < E.param / E.orbit (P.label i) :=
    Nat.div_pos (Nat.le_of_dvd E.pos (E.integral i)) (Nat.pos_of_dvd_of_pos (E.integral i) E.pos)
  obtain ⟨hb, hw⟩ := E.regular.unique hp
  refine ⟨hb, fun i => ?_⟩
  have h := Nat.div_mul_cancel (E.integral i)
  rwa [hw i, one_mul] at h

end EllipticRows

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter.LocalKind
variable {W : Type*} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

/-- This application concerns the actual occurrence map of a table entry. -/
theorem pairing_of_elliptic (T : PacketTable K) (x : Key K)
    (E : EllipticRows (T.packet x) V) : T.PairingBijection x := E.pairing.1

end Langlands.Endoscopy.ECR
