import Langlands.Endoscopy.ECR.NegativeStandard
import Langlands.Endoscopy.CoTempered.HighlyNonTempered
import Mathlib.Data.List.OfFn

/-! # Standard quotients of negative strings on the half-integral lattice -/

noncomputable section
namespace Langlands.Endoscopy.ECR.NegativePacking
open Langlands.Endoscopy.Classification CoTempered Multiset
universe g r s l v

variable {Λ : Type l} (ρ : Λ) (a : ℤ)

/-- Recover the endpoints from twice the midpoint and the length. -/
def halfLine : Line (HalfSegment Λ) where
  same b := b.ρ = ρ
  lo b := ((b.mid : ℝ) - (b.len : ℕ) + 1) / 2
  hi b := ((b.mid : ℝ) + (b.len : ℕ) - 1) / 2

/-- The integer `a` is twice the first exponent, `j` is the offset. -/
def interval (j : ℕ) : HalfSegment Λ := ⟨ρ, a + j, ⟨j + 1, Nat.succ_pos _⟩⟩

theorem endpoints (j : ℕ) : (halfLine ρ).lo (interval ρ a j) = (a : ℝ) / 2 ∧
    (halfLine ρ).hi (interval ρ a j) = (a : ℝ) / 2 + j := by
  constructor <;> simp [halfLine, interval] <;> ring

theorem sum_endpoints (b : HalfSegment Λ) : (halfLine ρ).weight b = (b.mid : ℝ) := by
  simp only [Line.weight, halfLine]
  ring

theorem ordered_iff {d : ℕ} (f : Fin d → HalfSegment Λ) :
    (halfLine ρ).Ordered (List.ofFn f) ↔ Antitone (fun j => (f j).mid) := by
  rw [Line.Ordered, List.pairwise_ofFn]
  simp only [sum_endpoints, Int.cast_le]
  constructor
  · intro h i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact h hlt
  · exact fun h _ _ hlt => h hlt.le

variable {ρ a} {n : ℕ} {k : ℕ → ℕ} {m m' : HalfMultisegment Λ}

theorem positive_add (ha : 0 < a) (hm : m'.Positive) :
    HalfMultisegment.Positive (negativeSegments (interval ρ a) n k + m') := by
  intro b hb
  rcases mem_add.mp hb with hb | hb
  · obtain ⟨j,_,rfl⟩ := segment_mem hb
    change 0 < a + j
    omega
  · exact hm b hb

variable {G G' K : LocalGroup.{g}} {S : StandardModules.{g,r,l} Λ}
  {π : G.Irr.{g,r}} {π' : G'.Irr.{g,r}} {τ τ' : K.Irr.{g,r}}
  {C : List (HalfSegment Λ) → SmoothRep.{0,g,v} ℂ G.X}
  {w t : List (HalfSegment Λ)}

/-- Identification with parabolic induction in the specified enumeration.
The simple head is required to exist, without identifying its label. -/
structure Realizes (S : StandardModules.{g,r,l} Λ) (G K : LocalGroup.{g})
    (τ : K.Irr.{g,r}) (C : List (HalfSegment Λ) → SmoothRep.{0,g,v} ℂ G.X)
    (l : List (HalfSegment Λ)) where
  parabolic : S.Induced G K ↑l
  order : List.ofFn parabolic.seg = l
  equiv : (C l).representation.Equiv (parabolic.ind τ)
  simple : ∃ z : G.Irr.{g,r}, HasHead (parabolic.ind τ) z

/-- Recognize the quotient in the definition using the actual induced
representation. The kernel comparison uses simplicity only for this order. -/
theorem Realizes.standard {l : List (HalfSegment Λ)} (A : Realizes S G K τ C l)
    (hp : HalfMultisegment.Positive (l : Multiset (HalfSegment Λ))) (ht : K.Tempered τ) (ho : (halfLine ρ).Ordered l)
    (hq : Onto π (C l)) : S.IsStandardModule π ↑l τ := by
  refine ⟨hp,ht,A.parabolic,(ordered_iff ρ A.parabolic.seg).mp (A.order.symm ▸ ho),?_⟩
  obtain ⟨q,hq⟩ := hq
  let p := q.comp A.equiv.symm.toIntertwiningMap
  have hs : Function.Surjective p := hq.comp A.equiv.symm.surjective
  obtain ⟨_,_,_,hk⟩ := A.simple
  have hi : (G.model π).IsIrreducible := π.val.exists_eq.choose_spec.choose
  exact ⟨p,hs,fun U hU r hr => (hk U hU r hr).trans (hk _ hi p hs).symm⟩

/-- The half-integral case of recovery with uniqueness stated for the
parabolic models of `StandardModules`. -/
theorem recoverHalf {D : Family.{g,s} G} {R : ℝ → Prop}
    (ha : 0 < a) (hm : S.IsStandardModule π m τ) (hm' : S.IsStandardModule π' m' τ')
    (H : Transpositions D) (hk : ∀ j, j ≤ n → 0 < k j) (hs : k (n+1) = 0)
    (hx : ∀ i l, ¬ Occurs π (D 0 ((i+1,i+1) :: l)))
    (h : Occurs π (D 0 (word k (n+1))))
    (A : Residual π (D (negativeSegments id n k) []) n k R)
    (B : Comparison π (D (negativeSegments id n k) []) (halfLine ρ) ((a : ℝ) / 2) R w t)
    (hw : (w : Multiset (HalfSegment Λ)) = negativeSegments (interval ρ a) n k)
    (ht : (t : Multiset (HalfSegment Λ)) = m')
    (models : ∀ l : List (HalfSegment Λ), (l : Multiset (HalfSegment Λ)) = ↑(w ++ t) → (halfLine ρ).Ordered l →
      Nonempty (Realizes S G K τ' B.C l))
    (unique : ∀ (u v : HalfMultisegment Λ) (σ σ' : K.Irr.{g,r}),
      S.IsStandardModule π u σ → S.IsStandardModule π v σ' → u = v ∧ σ = σ') :
    NegativeStringResult (interval ρ a) n k m m' τ τ' := by
  refine recover H hk hs hx h A B hw ht (fun j _ => ⟨rfl,(endpoints ρ a j).1⟩) ?_
  intro l he ho hq
  obtain ⟨M⟩ := models l he ho
  apply unique _ _ _ _ hm
  refine M.standard ?_ hm'.2.1 ho hq
  rw [he, ← coe_add, hw, ht]
  exact positive_add ha hm'.1

end Langlands.Endoscopy.ECR.NegativePacking
