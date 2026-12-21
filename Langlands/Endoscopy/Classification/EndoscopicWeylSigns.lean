import Mathlib.Combinatorics.Enumerative.Composition
import Langlands.Endoscopy.Classification.LeviSubdivision

/-! # Split block coordinates and Levi signs for an ordered pair of endoscopic factors

Combinatorial model of Hiraga's identity (1.1) (Xu, Appendix A, Proposition A.1) for
relative root systems of types `B`, `C` and `BC`. -/

namespace Langlands.Endoscopy.Classification.EndoscopicWeyl
open Finset

/-- The block sizes `a = [a₁, …, a_k]` of the standard Levi subgroups
`GL_{a₁} × ⋯ × GL_{a_k} × G(r - ∑ aᵢ)` of a group of relative rank `r` whose relative root
system has type `B`, `C` or `BC`: the lists of positive integers with sum at most `r`. -/
def levis (r : ℕ) : Finset (List ℕ) :=
  (range (r + 1)).biUnion fun t => univ.image fun c : Composition t => c.blocks

/-- All ways of writing each block size as a sum `aⱼ = xⱼ + yⱼ` of two natural numbers. -/
def splits : List ℕ → Finset (List (ℕ × ℕ))
  | [] => {[]}
  | k :: a => (range (k + 1)).biUnion fun x => (splits a).image (List.cons (x, k - x))

/-- Row labels modeling `Ω(M) \ Ω(G)_{M,H} / Ω(H)` for the block sizes `a` of `M`.
The first parts fit into the factor of relative rank `rp` and the second parts
fit into the factor of relative rank `rn`. -/
def weyl (rp rn : ℕ) (a : List ℕ) : Finset (List (ℕ × ℕ)) :=
  (splits a).filter fun L => (L.map Prod.fst).sum ≤ rp ∧ (L.map Prod.snd).sum ≤ rn

/-- Block coordinates for `M_ω` in the two factors, omitting zeros on each side. -/
def target (L : List (ℕ × ℕ)) : List ℕ × List ℕ :=
  ((L.map Prod.fst).filter (· ≠ 0), (L.map Prod.snd).filter (· ≠ 0))

theorem mem_levis {r : ℕ} {a : List ℕ} :
    a ∈ levis r ↔ (∀ k ∈ a, 0 < k) ∧ a.sum ≤ r := by
  simp only [levis, mem_biUnion, mem_range, Nat.lt_succ_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, c, rfl⟩
    exact ⟨fun _ => c.blocks_pos, by rw [c.blocks_sum]; exact ht⟩
  · rintro ⟨ha, hr⟩
    exact ⟨a.sum, hr, ⟨a, fun {_} => ha _, rfl⟩, rfl⟩

theorem sum_nonzero (a : List ℕ) : (a.filter (· ≠ 0)).sum = a.sum := by
  induction a with
  | nil => rfl
  | cons x a ih => by_cases hx : x = 0 <;> simp [hx] at ih ⊢ <;> exact ih

theorem nonzero_mem_levis {r : ℕ} {a : List ℕ} (ha : a.sum ≤ r) :
    a.filter (· ≠ 0) ∈ levis r := by
  refine mem_levis.mpr ⟨fun k hk => Nat.pos_of_ne_zero ?_, (sum_nonzero a).symm ▸ ha⟩
  simpa using (List.mem_filter.mp hk).2

theorem target_mem {rp rn : ℕ} {a : List ℕ} {L : List (ℕ × ℕ)} (h : L ∈ weyl rp rn a) :
    (target L).1 ∈ levis rp ∧ (target L).2 ∈ levis rn :=
  ⟨nonzero_mem_levis (mem_filter.mp h).2.1, nonzero_mem_levis (mem_filter.mp h).2.2⟩

/-- Parabolics in block coordinates, with split dimension given by the list length. -/
abbrev Parabolic (r : ℕ) := ↥(levis r)

/-- Ordered rows with one entry per admissible split. -/
def rows (r rp rn : ℕ) :
    LeviSubdivision.Rows.{0,0,0} (Parabolic r) (Parabolic rp × Parabolic rn) where
  Weyl a := ↥(weyl rp rn a.val)
  target _ L := (⟨(target L.val).1, (target_mem L.property).1⟩,
    ⟨(target L.val).2, (target_mem L.property).2⟩)
  ambient a := a.val.length
  endoscopic j := j.1.val.length + j.2.val.length

/-- The coefficient identity (Hiraga (1.1) in split dimension signs) for split block rows.
For each ordered pair `L`, the signed multiplicity is `(-1) ^ dim A_L`. -/
def SignStatement : Prop :=
  ∀ r rp rn : ℕ, rp + rn ≤ r → (rows r rp rn).Signs

end Langlands.Endoscopy.Classification.EndoscopicWeyl
