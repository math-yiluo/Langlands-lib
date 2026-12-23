import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOrthogonalCharts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenFlags
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentLevi

/-! The reflection in a stable even orthogonal flag. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm
open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
open SmoothModel

variable (m : ℕ) (s : Bool) (K : Type*) [RCLike K]
  (lab : Coord m → ℤ) (he : lab (mid m) = lab (mid' m))

include he in
theorem stable_block : IsBlockDiagonal lab (epsilon m s K).val.val := by
  cases s
  · intro i j hij
    change (monomial 1 (fun y : Coord m => if y = mid' m then -1 else (1 : Kˣ))).val i j = 0
    rw [monomial_apply, ite_eq_right]
    intro h
    exact (hij (congrArg lab (show i = j from h))).elim
  · exact reflection_block m K lab he

include he in
private theorem stable_vanish (B : ℤ → ℤ → Prop) (g : evenO m s K) :
    (∀ i j, B (lab i) (lab j) → (epsilon m s K * g).val.val i j = 0) ↔
      ∀ i j, B (lab i) (lab j) → g.val.val i j = 0 := by
  have step (x : evenO m s K) (hx : ∀ i j, B (lab i) (lab j) → x.val.val i j = 0)
      (i j : Coord m) (h : B (lab i) (lab j)) : (epsilon m s K * x).val.val i j = 0 := by
    change ((epsilon m s K).val.val * x.val.val) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hik : lab i = lab k
    · rw [hx k j (hik ▸ h), mul_zero]
    · rw [stable_block m s K lab he i k hik, zero_mul]
  refine ⟨fun h => ?_, step g⟩
  have h' := step _ h
  rwa [← mul_assoc, epsilon_square, one_mul] at h'

variable [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hl : ∀ i, lab (evenPerm m s i) = -lab i)
local notation "C" => evenCharts m s K hp
local notation "P" => FlagPair.pair (specialFlag m s K hp lab hl)
local notation "r" => evenRealized m s K hp

include he in
theorem stable_parabolic : (C).ε ∈ ((r).inclusion.ambient P).parabolicSubgroup := by
  change epsilon m s K ∈ ((evenInclusion m s K hp).ambient P).parabolicSubgroup
  rw [ambient_specialFlag, ParabolicPair.mem_parabolicSubgroup]
  let F := orthogonalFlag m s K hp lab hl
  exact Grading.map_parabolicSubalgebra ((F.ad_regular_iff F _).mpr (stable_block m s K lab he))

/-- Conjugation transport on the special induction data of a stable flag. -/
def stableTransport (he : lab (mid m) = lab (mid' m)) : (C).Outer P P :=
  (r).selfOuter P (stable_parabolic m s K lab he hp hl)

local notation "e" => stableTransport m s K lab hp hl he

variable (hr : s = false → ∀ a : K, star a = a)
include he hr

theorem stable_induction (g : evenO m s K) : IsUpper lab g.val.val ↔
    ∃ b h, h ∈ (P).inductionSubgroup ∧ g = (C).chart b h := by
  have hchart (b : Bool) (h : evenSO m s K) : IsUpper lab ((C).chart b h).val.val ↔
      h ∈ (P).inductionSubgroup := by
    rw [special_induction m s K hp hr lab hl]
    cases b
    · rfl
    · exact stable_vanish m s K lab he (fun i j => j < i) ((C).inc h)
  constructor
  · intro hg
    obtain ⟨b,h,rfl⟩ := (C).exists_chart g
    exact ⟨b,h,(hchart b h).mp hg,rfl⟩
  · rintro ⟨b,h,hh,rfl⟩
    exact (hchart b h).mpr hh

theorem stable_levi (g : evenO m s K) : IsBlockDiagonal lab g.val.val ↔
    g ∈ (r).fullLevi P (stable_parabolic m s K lab he hp hl) := by
  have hdiag (h : evenSO m s K) := (special_levi m s K hp hr lab hl h).symm
  have swap (h : evenSO m s K) : IsBlockDiagonal lab ((C).ε * (C).inc h).val.val ↔
      h ∈ (P).leviSubgroup :=
    (stable_vanish m s K lab he (· ≠ ·) ((C).inc h)).trans (hdiag h)
  constructor
  · intro hg
    rcases (C).cover g with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact ⟨h,(hdiag h).mp hg,Or.inl rfl⟩
    · exact ⟨h,(swap h).mp hg,Or.inr rfl⟩
  · rintro ⟨h,hh,rfl|rfl⟩
    · exact (hdiag h).mpr hh
    · exact (swap h).mpr hh

theorem stable_split_of_regular (hn : ¬ ExceptionalFlag m s lab) (X : (P).splitPart) :
    (e).split X = X := by
  have h := (orthogonal_induction m s K hp hr lab hl (epsilon m s K)).mpr
    ⟨fun i j hij => stable_block m s K lab he i j hij.ne', fun h => (hn h).elim⟩
  apply Subtype.ext
  unfold stableTransport
  rw [Component.Realized.selfOuter_split]
  rw [← ambient_specialFlag] at h
  exact (compact_mem_induction_iff ((r).inclusion.ambient P) (r).compact).mp
    h X X.property

theorem stable_parameter_of_regular (hn : ¬ ExceptionalFlag m s lab) (ν : (P).ComplexDual) :
    (e).parameter ν = ν := by
  apply DFunLike.ext
  intro X
  rw [Component.Outer.parameter_apply, stable_split_of_regular m s K lab he hp hl hr hn]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
