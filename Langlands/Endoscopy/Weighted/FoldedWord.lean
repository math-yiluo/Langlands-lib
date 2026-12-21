import Langlands.Endoscopy.Weighted.FoldedLift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group

/-! # Composing the rank one and adjacent-pair comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.FoldedLift
open scoped MatrixGroups

/-- One component in the expansion of a word. An adjacent pair is tagged
by the image of its highest root under the preceding reflections. -/
inductive Letter (K J ι : Type*) [Field K] [Group J] where
  | single (f : SL(2, K) →* J)
  | adjacent (i : ι) (f : SL(3, K) →* J)

variable {K J ι U : Type*} [Field K] [CharZero K] [Group J] [CommGroup U]

def Letter.ambient : Letter K J ι → J
  | .single f => f (reflection K)
  | .adjacent _ f => f (longest K)

def Letter.folded : Letter K J ι → J
  | .single f => f (reflection K)
  | .adjacent _ f => f (pinned K (reflection K))

def Letter.label : Letter K J ι → Option ι
  | .single _ => none
  | .adjacent i _ => some i

def ambient (w : List (Letter K J ι)) : J := (w.map Letter.ambient).prod

def folded (w : List (Letter K J ι)) : J := (w.map Letter.folded).prod

def labels (w : List (Letter K J ι)) : List ι := w.filterMap Letter.label

variable (sc : U →* J) (h : ι → U)

/-- The coroot in the fixed torus coordinates is obtained by conjugating
the local highest coroot at two by the ambient prefix. -/
def Transports (sc : U →* J) (h : ι → U) : J → List (Letter K J ι) → Prop
  | _, [] => True
  | p, .single f :: w => Transports sc h (p * f (reflection K)) w
  | p, .adjacent i f :: w => sc (h i) = p * f (two K) * p⁻¹ ∧
      Transports sc h (p * f (longest K)) w

theorem compare_prefix (w : List (Letter K J ι)) (p : J) (ht : Transports sc h p w) :
    sc ((labels w).map h).prod * (p * folded w) = p * ambient w := by
  induction w generalizing p with
  | nil => simp [labels, folded, ambient]
  | cons a w ih =>
    cases a with
    | single f =>
      rw [Transports] at ht
      simpa only [labels, List.filterMap_cons, Letter.label, folded, ambient, List.map_cons,
        List.prod_cons, Letter.ambient, Letter.folded, mul_assoc] using ih _ ht
    | adjacent i f =>
      rw [Transports] at ht
      simp only [labels, List.filterMap_cons, Letter.label, folded, ambient, List.map_cons,
        List.prod_cons, Letter.ambient, Letter.folded, reflection_eq, map_mul, map_inv]
      rw [← map_mul sc, mul_comm (h i), map_mul, ht.1]
      refine Eq.trans ?_ (Eq.trans (ih _ ht.2) (mul_assoc _ _ _))
      unfold labels folded
      group

/-- If each inversion of the indicated type occurs once, its coroot
at one half appears once on the left of the ambient representative. -/
theorem compare_word [DecidableEq ι] (w : List (Letter K J ι)) (s : Finset ι)
    (ht : Transports sc h 1 w) (hn : (labels w).Nodup) (hs : (labels w).toFinset = s) :
    folded w = (sc (∏ i ∈ s, h i))⁻¹ * ambient w := by
  rw [← hs, List.prod_toFinset h hn, eq_inv_mul_iff_mul_eq]
  simpa only [one_mul] using compare_prefix sc h w 1 ht

end Langlands.Endoscopy.Weighted.FoldedLift
