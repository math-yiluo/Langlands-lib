import Langlands.Endoscopy.CoTempered.JacquetWord
import Langlands.Endoscopy.ECR.NegativePacking

/-! # Extracting an ordered prefix with unspecified tail -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR.NegativeExtraction ECR.NegativePacking MixedEndpoint
open Langlands.MoeglinWaldspurger.Derivation Langlands.Classification.LeftCuspidalDerivative
open SmoothRep
open scoped Classical
universe f q w

namespace JacquetPrefix
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{f} p) (P : F.TopologicalData)
  (ρ : P.CuspidalDatum.{max f q,f}) (x : ℝ) (z : ℤ) {n : ℕ} (D : GLObject.{f,q} F P n)
  {U : Type w} (N : ℕ → Module.End ℕ (U →₀ ℕ)) (d : ℕ)

/-- A list of offsets `i` specifies cuspidal factors at `x + z - i`, from left to right. -/
def product : (s : List ℕ) → GLObject.{f,q} F P (powerRank ρ.rank s.length n)
  | [] => D
  | i :: s => powerProduct F P (cuspRep F P ρ x (z-i)) 1 (product s)

private theorem finiteProduct (hD : letI := P.topology; D.HasFiniteLength) (s : List ℕ) :
    letI := P.topology; (product F P ρ x z D s).HasFiniteLength := by
  induction s with
  | nil => exact hD
  | cons i s ih => exact powerProduct_hasFiniteLength (cuspRep F P ρ x (z-i)) 1 ih

/-- Read the first offset by the rightmost operator. -/
def operators : List ℕ → Module.End ℕ (U →₀ ℕ)
  | [] => 1
  | i :: s => operators s * N (d+2*i)

theorem append (s t : List ℕ) : operators N d (s ++ t) = operators N d t * operators N d s := by
  induction s with
  | nil => simp [operators]
  | cons i s ih => rw [List.cons_append, operators, ih, operators, mul_assoc]

private theorem repeated (i m : ℕ) : operators N d (List.replicate m i) = N (d+2*i) ^ m := by
  induction m with
  | zero => simp [operators]
  | succ m ih => rw [List.replicate_succ, operators, ih, pow_succ]

/-- For a run of singletons above the initial power the prefix operators are
exactly the ordered word. -/
theorem packed {k : ℕ → ℕ} {m j : ℕ} (start : k 0 = m)
    (next : ∀ i, 0 < i → i ≤ j → k i = 1) :
    operators N d ((word k (j+1)).map Prod.fst) = JacquetWord.applyWord N d m j := by
  unfold JacquetWord.applyWord
  induction j with
  | zero => rw [word, word, List.nil_append, List.map_replicate, repeated, start,
      Nat.mul_zero, Nat.add_zero, MixedTail.rise, one_mul]
  | succ j ih =>
    rw [word, List.map_append, append, ih (fun i hi hj => next i hi (by omega)),
      List.map_replicate, repeated, next _ (by omega) le_rfl, pow_one, MixedTail.rise, mul_assoc]

variable {F P ρ x z D N d} {G : ℕ → LocalGroup.{f}} [∀ n, NonarchimedeanGroup (G n).X]
    {L : Line F P ρ x G U} {b : ℕ} {allowed : ℕ → Prop}

private theorem extract (hd : 2 ≤ d) (off : 2 * (x + (z : ℝ)) + (d : ℝ) = 1)
    (reads : L.Reads b N allowed) (hD : letI := P.topology; D.HasFiniteLength)
    (s : List ℕ) (ha : ∀ i ∈ s, allowed (d+2*i)) (fit : powerRank ρ.rank s.length n ≤ b)
    (π : GroupObject.{f,q} G (powerRank ρ.rank s.length n)) (hπ : π.IsIrreducible)
    (emb : IsSubrepresentation π (L.induce _ (product F P ρ x z D s))) :
    operators N d s (atom (L.name _ (irreducibleIsoClass π hπ))) ≠ 0 := by
  let _ := P.topology
  induction s with
  | nil => simp [operators, atom]
  | cons i s ih =>
    have hy : 2 * (x + ((z - (i : ℤ) : ℤ) : ℝ)) + ((d+2*i : ℕ) : ℝ) = 1 := by
      push_cast
      linarith
    obtain ⟨C,hC,sub,hpos⟩ := reads.step (ha i (List.mem_cons_self)) (by omega) hy fit
      (product F P ρ x z D s) (finiteProduct F P ρ x z D hD s) π hπ emb
    have hn := ih (fun a h => ha a (List.mem_cons_of_mem _ h))
      ((Nat.le_add_left _ ρ.rank).trans fit) C hC sub
    have le : atom (L.name _ (irreducibleIsoClass C hC)) ≤
        N (d+2*i) (atom (L.name _ (irreducibleIsoClass π hπ))) :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hpos)
    obtain ⟨r,hr⟩ := exists_add_of_le le
    rw [operators, Module.End.mul_apply, hr, map_add]
    intro h
    apply hn
    ext j
    have hz := DFunLike.congr_fun h j
    rw [Finsupp.add_apply, Finsupp.zero_apply] at hz
    exact (Nat.add_eq_zero_iff.mp hz).1

end JacquetPrefix

/-- A realization of an embedding with prescribed initial cuspidal factors
and any finite-length GL remainder. The multiplicity formula is only used
at the lengths read off the list. -/
structure JacquetPrefix {U : Type w} (N : ℕ → Module.End ℕ (U →₀ ℕ)) (a : U)
    (d : ℕ) (s : List ℕ) where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{f} p
  P : F.TopologicalData
  ρ : P.CuspidalDatum.{max f q,f}
  x : ℝ
  z : ℤ
  offset : 2 * (x + (z : ℝ)) + (d : ℝ) = 1
  G : ℕ → LocalGroup.{f}
  [ng : ∀ n, NonarchimedeanGroup (G n).X]
  line : Line F P ρ x G U
  n : ℕ
  D : GLObject.{f,q} F P n
  finite : letI := P.topology; D.HasFiniteLength
  π : GroupObject.{f,q} G (powerRank ρ.rank s.length n)
  start : π.IsIrreducible
  source : line.name _ (irreducibleIsoClass π start) = a
  reads : line.Reads (powerRank ρ.rank s.length n) N (fun e => ∃ i ∈ s, e = d+2*i)
  sub : IsSubrepresentation π (line.induce _ (JacquetPrefix.product F P ρ x z D s))

namespace JacquetPrefix
variable {U : Type w} {N : ℕ → Module.End ℕ (U →₀ ℕ)} {a : U} {d : ℕ} {s : List ℕ}

/-- The ordered operator product cannot vanish at the source class. -/
theorem detect (M : JacquetPrefix.{f,q,w} N a d s) (hd : 2 ≤ d) :
    operators N d s (Finsupp.single a 1) ≠ 0 := by
  let _ := M.prime
  let _ := M.ng
  rw [← M.source]
  exact extract hd M.offset M.reads M.finite s (fun i h => ⟨i,h,rfl⟩) le_rfl M.π M.start M.sub

/-- In particular a single offset detects the corresponding one-step derivative. -/
theorem single {i : ℕ} (M : JacquetPrefix.{f,q,w} N a d [i]) (hd : 2 ≤ d) :
    N (d+2*i) (Finsupp.single a 1) ≠ 0 := by
  simpa only [operators, one_mul] using M.detect hd

end JacquetPrefix
end Langlands.Endoscopy.CoTempered
