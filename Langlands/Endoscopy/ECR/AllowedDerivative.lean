import Langlands.Endoscopy.ECR.TopPacketDerivative
import Langlands.Endoscopy.Packet.JordanDerivative

/-! # Testing a top derivative on one good occurrence -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet Packet.JordanOrder DerivativeRank
open scoped Classical
variable {W ι κ I J U : Type*} [Fintype ι] [Fintype κ]
    {P : GoodFamily ι} {Q : GoodFamily κ} {b : W × ℕ}

/-- At a longer block compare with all predecessors, and at length two
require the trivial value on the deleted generator. -/
def CanShorten (a : ι → ℕ) (ρ : ι → W) (χ : ι → ℂ) (j : ι) : Prop :=
  CanLower a ρ χ j ∨ (a j = 2 ∧ χ j = 1)

variable {a : ι → ℕ} {ρ : ι → W} {j : ι} {A : JordanShortening P Q b}

/-- All occurrences of the distinguished block give the same test, even
when some other block already has the new label. -/
theorem JordanShortening.canShorten_iff (h : ∀ u, A.label u = (ρ u, a u)) (hj : A.label j = b)
    (χ : AddChar P.Full ℂ) :
    CanShorten a ρ (fun u => χ (P.gen u)) j ↔ ¬ A.Exceptional χ := by
  have ej : (ρ j,a j) = b := (h j).symm.trans hj
  have lj : a j = b.2 := congrArg Prod.snd ej
  have rj : ρ j = b.1 := congrArg Prod.fst ej
  have same (i : ι) (hi : A.label i = b) : χ (P.gen i) = χ (P.gen j) :=
    congrArg χ (P.gen_eq ((A.source i j).mpr (hi.trans hj.symm)))
  constructor
  · intro hc
    rintro (⟨hl,i,hi,hχ⟩ | ⟨hl,i,k,hi,hk,hχ⟩)
    · have hone : χ (P.gen j) = 1 := (hc.resolve_left (fun he => by have := he.1; omega)).2
      rw [same i hi, hone] at hχ
      norm_num at hχ
    · have hh := hc.resolve_right (fun he => by have := he.1; omega)
      obtain ⟨hr,ha⟩ := Prod.mk.inj ((h k).symm.trans hk)
      exact hχ ((same i hi).trans (hh.2 k (hr.trans rj.symm) (by omega)).symm)
  · intro hn
    have := A.length
    by_cases hl : b.2 = 2
    · exact Or.inr ⟨lj.trans hl, ((A.descendable_iff χ).mpr hn).1 j
        ((A.missing j).mpr ⟨hj,hl⟩)⟩
    · refine Or.inl ⟨by omega, ?_⟩
      intro k hr ha
      have hk : A.label k = (b.1,b.2 - 2) := by rw [h,hr,rj,← lj,← ha,Nat.add_sub_cancel]
      exact Classical.byContradiction fun hne => hn (.inr ⟨by omega,j,k,hj,hk,Ne.symm hne⟩)

namespace TopPacketDerivative
variable {L : PairedPacket I P.Full} {M : PairedPacket J Q.Full}
    {F : Module.End ℕ (U →₀ ℕ)} {k : ℕ} {s : I ↪ U} {t : J ↪ U}
    (H : TopPacketDerivative A L M F k s t)
    (h : ∀ u, A.label u = (ρ u, a u)) (hj : A.label j = b)

include H h hj

theorem nonzero_iff (i : L.Occ) : coeff F k s t (L.label i) ≠ 0 ↔
    CanShorten a ρ (fun u => L.pairing i (P.gen u)) j :=
  (not_congr (H.zero_iff i)).trans (JordanShortening.canShorten_iff h hj _).symm

theorem power_nonzero_iff (hr : DerivativeRank F k s t) (i : L.Occ) :
    (F ^ k) (Finsupp.single (s (L.label i)) 1) ≠ 0 ↔
      CanShorten a ρ (fun u => L.pairing i (P.gen u)) j :=
  (not_congr (H.power_zero_iff hr i)).trans (JordanShortening.canShorten_iff h hj _).symm

/-- Identify the surviving occurrence and all retained generator values
before dividing the iterated derivative by the factorial. -/
theorem survivor (hr : DerivativeRank F k s t) (i : L.Occ)
    (hc : CanShorten a ρ (fun u => L.pairing i (P.gen u)) j) :
    ∃! z : M.Occ, (F ^ k) (Finsupp.single (s (L.label i)) 1) =
      Finsupp.single (t (M.label z)) k.factorial ∧
      ∀ u, M.pairing z (Q.gen u) = L.pairing i (P.gen (A.f u)) := by
  obtain ⟨z,hz,_⟩ := H.existsUnique_member i ((H.nonzero_iff h hj i).mpr hc)
  have hm := (H.eq_single_iff i z).mp hz
  have hp := H.power_single hr i z hm
  refine ⟨z, ⟨hp, ?_⟩, ?_⟩
  · intro u
    rw [hm, A.respects.quotient_gen]
  · intro y hy
    exact H.simple (t.injective (Finsupp.single_left_injective (Nat.factorial_ne_zero k)
      (hy.1.symm.trans hp)))

end TopPacketDerivative
end Langlands.Endoscopy.ECR
