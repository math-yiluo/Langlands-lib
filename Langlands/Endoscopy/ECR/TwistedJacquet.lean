import Langlands.Endoscopy.ECR.JacquetDiagram

/-! # Stable packet derivatives by twisted transfer -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet
open scoped Classical
universe u v w i g r o t t' z

/-- The two divided derivatives of orders `k` and `k+1` satisfy the
irreducibility and uniqueness conclusions of Lemma C.2.2 at order `k`. -/
structure HighestRule {I J R : Type*} (D : I → J →₀ ℂ) (E : I → R →₀ ℂ) : Prop where
  irreducible : ∀ p, E p = 0 → D p ≠ 0 → ∃ q, D p = Finsupp.single q 1
  unique : ∀ p p', E p = 0 → D p ≠ 0 → D p = D p' → p = p'

namespace HighestRule
variable {I J R B : Type*} [AddCommGroup B] {D : I → J →₀ ℂ} {E : I → R →₀ ℂ}
    {L : PairedPacket I B} (h : HighestRule D E)
include h

theorem simple (hl : L.MultiplicityFree) (hz : ∀ i, E (L.label i) = 0) (q : J) :
    (∑ i, D (L.label i)) q = 0 ∨ (∑ i, D (L.label i)) q = 1 := by
  have aux (i : L.Occ) (hi : D (L.label i) q ≠ 0) : D (L.label i) = Finsupp.single q 1 := by
    obtain ⟨r, hr⟩ := h.irreducible _ (hz i) (fun he => hi (by rw [he]; rfl))
    by_cases he : r = q
    · exact he ▸ hr
    · exact (hi (by simp [hr, he])).elim
  rw [Finsupp.finsetSum_apply]
  by_cases hn : ∃ i, D (L.label i) q ≠ 0
  · obtain ⟨i, hi⟩ := hn
    right
    rw [Fintype.sum_eq_single i]
    · simp [aux i hi]
    · intro j hji
      by_contra hj
      exact hji (hl (h.unique _ _ (hz j) (fun he => hj (by rw [he]; rfl))
        ((aux j hj).trans (aux i hi).symm)))
  · exact Or.inl (Finset.sum_eq_zero (fun i _ => Classical.byContradiction fun hi => hn ⟨i, hi⟩))

end HighestRule

/-- A one-step transfer on the space `V` of stable characters across ranks.
`top` and `above` concern twisted characters in `W`. The coefficient maps
read the two ranks of the ordinary derivatives on stable packet sums. -/
structure TwistedJacquet {I J R B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (L : PairedPacket I B) (M : PairedPacket J C) (D : I → J →₀ ℂ) (E : I → R →₀ ℂ)
    (k : ℕ) (ε : ℂ) where
  V : Type t
  W : Type t'
  [addV : AddCommGroup V]
  [addW : AddCommGroup W]
  [moduleV : Module ℂ V]
  [moduleW : Module ℂ W]
  ordinary : Module.End ℂ V
  twisted : Module.End ℂ W
  transfer : V →ₗ[ℂ] W
  injective : Function.Injective transfer
  intertwines : ∀ v, transfer (ordinary v) = twisted (transfer v)
  start : V
  finish : V
  source : W
  target : W
  source_eq : transfer start = source
  target_eq : transfer finish = target
  top : divided twisted k source = ε • target
  above : divided twisted (k+1) source = 0
  read : V →ₗ[ℂ] (J →₀ ℂ)
  readNext : V →ₗ[ℂ] (R →₀ ℂ)
  read_finish : read finish = M.packetVector 0
  read_top : read (divided ordinary k start) = ∑ i, D (L.label i)
  read_above : readNext (divided ordinary (k+1) start) = ∑ i, E (L.label i)

attribute [instance] TwistedJacquet.addV TwistedJacquet.addW
  TwistedJacquet.moduleV TwistedJacquet.moduleW

namespace TwistedJacquet
variable {I J R B C : Type*} [AddCommGroup B] [AddCommGroup C]
    {L : PairedPacket I B} {M : PairedPacket J C} {D : I → J →₀ ℂ} {E : I → R →₀ ℂ}
    {k : ℕ} {ε : ℂ} (H : TwistedJacquet L M D E k ε)
include H

theorem commutes (n : ℕ) (v : H.V) :
    H.transfer (divided H.ordinary n v) = divided H.twisted n (H.transfer v) := by
  simp only [divided, LinearMap.smul_apply, map_smul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, H.intertwines, ih,
      Module.End.mul_apply]

theorem stable_top : divided H.ordinary k H.start = ε • H.finish := by
  apply H.injective
  rw [H.commutes, H.source_eq, H.top, map_smul, H.target_eq]

theorem stable_above : divided H.ordinary (k+1) H.start = 0 := by
  apply H.injective
  rw [H.commutes, H.source_eq, H.above, map_zero]

theorem vanish (he : ∀ i r, ∃ n : ℕ, E (L.label i) r = (n : ℂ)) (i : L.Occ) :
    E (L.label i) = 0 := by
  ext r
  choose n hn using fun j => he j r
  have hs := congrArg (fun v : R →₀ ℂ => v r) H.read_above.symm
  simp only [H.stable_above, map_zero, Finsupp.zero_apply, Finsupp.finsetSum_apply, hn,
    ← Nat.cast_sum, Nat.cast_eq_zero] at hs
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (n j))).mp hs i
    (Finset.mem_univ _)
  rw [hn, hi, Nat.cast_zero, Finsupp.zero_apply]

theorem stable (hl : L.MultiplicityFree) (he : ∀ i r, ∃ n : ℕ, E (L.label i) r = (n : ℂ))
    (h : HighestRule D E) : L.StableDerivative M D ε := by
  refine ⟨?_, h.simple hl (H.vanish he), ?_⟩
  · intro i q
    by_cases hz : D (L.label i) = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨r, hr⟩ := h.irreducible _ (H.vanish he i) hz
    by_cases hrq : r = q
    · exact ⟨1, by simp [hr, hrq]⟩
    · exact ⟨0, by simp [hr, hrq]⟩
  · rw [← H.read_top, H.stable_top, map_smul, H.read_finish]

end TwistedJacquet

namespace TwistedJacquet
open Spectrum
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P Q : Parameter.{u,v,w,i} C} {L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P}
    {M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q} {R : Type z}
    {D : S.Irr P.group → S.Irr Q.group →₀ ℂ} {E : S.Irr P.group → R →₀ ℂ}
    {copies : Finset P.I} {ε : ℂ} (H : TwistedJacquet L M D E copies.card ε)

/-- Supply the stable scalar datum for the induction of Corollary C.4.2. -/
def datum (hl : L.MultiplicityFree) (he : ∀ i r, ∃ n : ℕ, E (L.label i) r = (n : ℂ))
    (h : HighestRule D E) (hm : M.MultiplicityFree) (j : M.Occ)
    (h0 : copies.card = 0 → ε = 1) (h1 : copies.card = 1 → ε = 1 ∨ ε = -1) :
    ScalarDatum S where
  P := P
  Q := Q
  L := L
  M := M
  D := D
  copies := copies
  ε := ε
  stable := H.stable hl he h
  simple := hm
  index := j
  zero := h0
  sign := h1

/-- A stable factor of the ordinary Jacquet diagram. Evaluation at one
label represents the target packet line inside the stable space. -/
def side {N : ScalarDatum S} {R : Type z} {E : S.Irr N.P.group → R →₀ ℂ}
    (A : TwistedJacquet N.L N.M N.D E N.copies.card N.ε) : StableSide N where
  V := A.V
  J := A.ordinary
  start := A.start
  output := (Finsupp.lapply (N.M.label N.index)).smulRight A.finish
  top := by
    rw [A.stable_top, N.stable.stable, map_smul, LinearMap.smulRight_apply,
      Finsupp.lapply_apply, N.M.packetVector_label N.simple, AddChar.map_zero_eq_one, one_smul]
  above := A.stable_above

theorem side_finish {N : ScalarDatum S} {R : Type z} {E : S.Irr N.P.group → R →₀ ℂ}
    (A : TwistedJacquet N.L N.M N.D E N.copies.card N.ε) :
    (A.side (N := N)).finish = A.finish := by
  change N.M.packetVector 0 (N.M.label N.index) • A.finish = A.finish
  rw [N.M.packetVector_label N.simple, AddChar.map_zero_eq_one, one_smul]

end TwistedJacquet
end Langlands.Endoscopy.ECR
