import Langlands.Endoscopy.ECR.StableSubspace

/-! # The stable factors in a discrete packet comparison -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet DerivativeRank
open scoped Classical
universe u v w i g r o t z

namespace TwistedJacquet
variable {U I J R B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {F : Module.End ℕ (U →₀ ℕ)} {k : ℕ} {s : I ↪ U} {t : J ↪ U}
    {L : PairedPacket I B} {M : PairedPacket J C} {E : I → R →₀ ℂ} {ε : ℂ}
    (H : TwistedJacquet L M (coeff F k s t) E k ε)

private theorem effective_small (hk : k ≤ 1) (p : I) (q : J) :
    ∃ n : ℕ, coeff F k s t p q = (n : ℂ) := by
  refine ⟨(F ^ k) (Finsupp.single (s p) 1) (t q), ?_⟩
  have h : k.factorial = 1 := by interval_cases k <;> rfl
  rw [coeff_apply, h, Nat.cast_one, inv_one, one_mul]

include H

/-- An effective total derivative cannot be the negative of a nonempty
multiplicity-free packet. Small orders have factorial one. -/
theorem positive_sign (hk : k ≤ 1) (hm : M.MultiplicityFree) (j : M.Occ)
    (hs : ε = 1 ∨ ε = -1) : ε = 1 := by
  apply hs.resolve_right
  intro he
  have hsum := congrArg (fun v : J →₀ ℂ => v (M.label j)) H.read_top.symm
  choose n hn using fun i => effective_small (F := F) (s := s) (t := t) hk (L.label i) (M.label j)
  simp only [H.stable_top, map_smul, H.read_finish, Finsupp.finsetSum_apply, hn, ← Nat.cast_sum,
    Finsupp.smul_apply, M.packetVector_label hm, AddChar.map_zero_eq_one, smul_eq_mul, mul_one,
    he] at hsum
  have hzero : ((∑ i, n i) + 1 : ℕ) = 0 := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_add, Nat.cast_one, hsum, neg_add_cancel, Nat.cast_zero]
  exact Nat.succ_ne_zero _ hzero

theorem stable_small (hk : k ≤ 1) (hm : M.MultiplicityFree) (j : M.Occ)
    (hs : ε = 1 ∨ ε = -1) : L.StableDerivative M (coeff F k s t) 1 := by
  have hsum : ∑ i, coeff F k s t (L.label i) = M.packetVector 0 := by
    rw [← H.read_top, H.stable_top, map_smul, H.read_finish, H.positive_sign hk hm j hs, one_smul]
  refine ⟨fun _ => effective_small hk _, ?_, by rw [hsum, one_smul]⟩
  intro q
  rw [hsum]
  by_cases hq : ∃ a, M.label a = q
  · obtain ⟨a,rfl⟩ := hq
    exact Or.inr (by rw [M.packetVector_label hm, AddChar.map_zero_eq_one])
  left
  rw [PairedPacket.packetVector, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a _
  have hn : M.label a ≠ q := fun e => hq ⟨a,e⟩
  simp [hn]

end TwistedJacquet

namespace Spectrum
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

/-- The twisted calculation for a factor with at most one selected copy.
The signed equality and next vanishing are on transferred packet sums. -/
structure SmallFactor (S : Spectrum.{u,v,w,g,r} C) where
  P : Parameter.{u,v,w,i} C
  Q : Parameter.{u,v,w,i} C
  L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P
  M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q
  copies : Finset P.I
  small : copies.card ≤ 1
  simple : M.MultiplicityFree
  index : M.Occ
  U : Type t
  F : Module.End ℕ (U →₀ ℕ)
  src : S.Irr P.group ↪ U
  tgt : S.Irr Q.group ↪ U
  A : StableSubspace.{z,t} F
  start : packet src L ∈ A.stable
  finish : packet tgt M ∈ A.stable
  ε : ℂ
  sign : ε = 1 ∨ ε = -1
  top : divided A.K copies.card (A.T ⟨packet src L, start⟩) = ε • A.T ⟨packet tgt M, finish⟩
  above : divided A.K (copies.card+1) (A.T ⟨packet src L, start⟩) = 0

namespace SmallFactor
variable (B : SmallFactor.{u,v,w,i,g,r,o,t,z} S)

def diagram := B.A.diagram B.start B.finish (Function.Embedding.refl B.U) B.copies.card
  B.ε _ _ rfl rfl B.top B.above

theorem scalar : B.ε = 1 := B.diagram.positive_sign B.small B.simple B.index B.sign

def datum : ScalarDatum S where
  P := B.P
  Q := B.Q
  L := B.L
  M := B.M
  D := coeff B.F B.copies.card B.src B.tgt
  copies := B.copies
  ε := 1
  stable := B.diagram.stable_small B.small B.simple B.index B.sign
  simple := B.simple
  index := B.index
  zero := fun _ => rfl
  sign := fun _ => Or.inl rfl

def normalized := B.A.diagram B.start B.finish (Function.Embedding.refl B.U) B.copies.card
  1 _ _ rfl rfl (by rw [B.top, B.scalar]) B.above

def side : StableSide B.datum := TwistedJacquet.side (N := B.datum) B.normalized

theorem finish_eq : B.side.finish = (⟨packet B.tgt B.M, B.finish⟩ : B.A.stable) :=
  TwistedJacquet.side_finish (N := B.datum) B.normalized

end SmallFactor
end Spectrum
end Langlands.Endoscopy.ECR
