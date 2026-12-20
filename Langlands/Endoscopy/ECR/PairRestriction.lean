import Langlands.Endoscopy.ECR.PreviousDerivative
import Langlands.Endoscopy.CoTempered.NeighborSign
import Langlands.Endoscopy.Packet.Branching

/-! # Restriction of the pairing through the shorter segment induction -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Packet CoTempered
open scoped Classical
variable {W U : Type*} {S : DerivativeSystem W} {j : S.Rep ↪ U}
    {F G A : Module.End ℕ (U →₀ ℕ)} {r σ : S.Rep} {extra : Multiset (W × ℕ)}

/-- Tempered constituents of induction by pairs of blocks, with their
parameter and values at the generators of the old component group. -/
def PairRestriction (S : DerivativeSystem W) (j : S.Rep ↪ U) (r : S.Rep)
    (A : Module.End ℕ (U →₀ ℕ)) (extra : Multiset (W × ℕ)) : Prop :=
  ∀ u, A (Finsupp.single (j r) 1) u ≠ 0 → ∃ t, j t = u ∧ S.param t = S.param r + extra ∧
    ∀ c e, (c,e) ∈ S.param r → S.gen t c e = S.gen r c e

/-- Extract the restriction law from the weighted character identity for
induction and identification of the old generators on both sides. -/
theorem PairRestriction.of_branching {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite X]
    {L : PairedPacket S.Rep X} {P : PairedPacket U Y} {f : X →+ Y}
    (h : L.Branching P f (fun t => DerivativeRank.toComplex (A (Finsupp.single (j t) 1))))
    (hl : Function.Injective L.pairing) (hp : P.MultiplicityFree) (i : L.Occ)
    (t : P.Occ → S.Rep) (lab : ∀ k, P.label k = j (t k))
    (par : ∀ k, S.param (t k) = S.param (L.label i) + extra)
    (gen : ∀ c e, (c,e) ∈ S.param (L.label i) → ∃ x, L.pairing i x = S.gen (L.label i) c e ∧
      ∀ k, P.pairing k (f x) = S.gen (t k) c e) : PairRestriction S j (L.label i) A extra := by
  intro u hu
  have hn : DerivativeRank.toComplex (A (Finsupp.single (j (L.label i)) 1)) u ≠ 0 := by
    change (A (Finsupp.single (j (L.label i)) 1) u : ℂ) ≠ 0
    exact_mod_cast hu
  obtain ⟨k,rfl⟩ : u ∈ Set.range P.label := by
    by_contra hne
    exact hn (h.outside hl i hne)
  refine ⟨t k,(lab k).symm,par k,?_⟩
  intro c e hce
  obtain ⟨x,hx,hy⟩ := gen c e hce
  exact (hy k).symm.trans (((h.occurs_iff hl hp i k).mp hn x).trans hx)

theorem PairRestriction.single (H : PairRestriction S j r A extra)
    (h : A (Finsupp.single (j r) 1) = Finsupp.single (j σ) 1) :
    S.param σ = S.param r + extra ∧ ∀ c e, (c,e) ∈ S.param r → S.gen σ c e = S.gen r c e := by
  obtain ⟨t,ht,hp,hg⟩ := H (j σ) (by simp [h])
  exact j.injective ht ▸ And.intro hp hg

namespace PreviousDerivative

/-- For odd multiplicity the two inductions start at the same smaller
packet. Integrality at order `k-1` follows from the power calculation. -/
theorem restrict_odd {k : ℕ} (D : PreviousDerivative F (j σ) k)
    (hk : Odd k) (hz : (F ^ k) (Finsupp.single (j σ) 1) = 0)
    (hF : CuspidalDerivative F G) (hr : D.r = j r)
    {old new : Multiset (W × ℕ)} (ha : PairRestriction S j r (D.A ^ D.l) old)
    (hb : PairRestriction S j r (D.B ^ D.l) new) :
    S.param σ = S.param r + old ∧ ∃ τ,
      (F ^ (k-1)) (Finsupp.single (j σ) 1) = Finsupp.single (j τ) (k-1).factorial ∧
      S.param τ = S.param r + new ∧
      ∀ c e, (c,e) ∈ S.param r → S.gen τ c e = S.gen σ c e := by
  obtain ⟨hp,hg⟩ := ha.single (σ := σ) (by rw [← hr,D.induced])
  have hi (u : U) : (k-1).factorial ∣ (F ^ (k-1)) (Finsupp.single (j σ) 1) u := by
    rw [D.odd hk hz, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  obtain ⟨q,hq,hbq⟩ := D.single hz hF hi
  have hn : D.n = 0 := by
    obtain ⟨m,hm⟩ := hk
    have hs := D.size
    exact D.base.resolve_right (by rintro ⟨h,_⟩; omega)
  rw [hn,pow_zero,Module.End.one_apply,hr] at hbq
  obtain ⟨τ,hτ,ht,he⟩ := hb q (by simp [hbq])
  exact ⟨hp,τ,by rw [hτ,hq],ht,fun c e h => (he c e h).trans (hg c e h).symm⟩

/-- The two equal extra copies pass from length `d` to `d-2` while the
one old copy at `d` and all other old generators retain their values. -/
theorem restrict_three [DecidableEq W] {φ : Multiset (W × ℕ)} {b : W} {d : ℕ}
    (hd : 3 ≤ d) (hp : S.param σ = φ + Multiset.replicate 2 (b,d)) (hc : φ.count (b,d) = 1)
    (D : PreviousDerivative F (j σ) ((S.param σ).count (b,d)))
    (hz : (F ^ (S.param σ).count (b,d)) (Finsupp.single (j σ) 1) = 0)
    (hF : CuspidalDerivative F G) (hr : D.r = j r)
    (ha : PairRestriction S j r D.A (Multiset.replicate 2 (b,d)))
    (hb : PairRestriction S j r D.B (if 2 < d then Multiset.replicate 2 (b,d-2) else 0)) :
    ∃ τ, (F ^ 2) (Finsupp.single (j σ) 1) = Finsupp.single (j τ) 2 ∧
      S.param τ = φ + Multiset.replicate 2 (b,d-2) ∧
      ∀ c e, (c,e) ∈ φ → S.gen τ c e = S.gen σ c e := by
  rw [ite_eq_left (show 2 < d from hd)] at hb
  have hk : (S.param σ).count (b,d) = 3 := by
    rw [hp, Multiset.count_add, hc, Multiset.count_replicate_self]
  have hl : D.l = 1 := by
    have h := D.size
    rcases D.base with hn | ⟨hn,_⟩ <;> omega
  obtain ⟨hp',τ,hq,ht,hg⟩ := D.restrict_odd (by rw [hk]; exact ⟨1,rfl⟩) hz hF hr
    (old := Multiset.replicate 2 (b,d)) (new := Multiset.replicate 2 (b,d-2))
    (by rw [hl,pow_one]; exact ha) (by rw [hl,pow_one]; exact hb)
  have he : S.param r = φ := add_right_cancel (hp'.symm.trans hp)
  rw [he] at ht hg
  rw [hk] at hq
  exact ⟨τ,hq,ht,hg⟩

end PreviousDerivative
end Langlands.Endoscopy.ECR
