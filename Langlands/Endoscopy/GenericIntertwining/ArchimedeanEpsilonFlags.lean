import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenFlags

/-! # The reflection action on special orthogonal flags and the residual split line -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
open SmoothModel

variable (m : ℕ) (s : Bool) (K : Type*) [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (lab : Coord m → ℤ) (hl : ∀ i, lab (evenPerm m s i) = -lab i)

/-- Permutation on diagonal entries induced by the plane reflection. -/
def epsilonPerm : Equiv.Perm (Coord m) := if s then Equiv.swap (mid m) (mid' m) else 1

theorem epsilonPerm_dual (hl : ∀ i, lab (evenPerm m s i) = -lab i) :
    ∀ i, (lab ∘ epsilonPerm m s) (evenPerm m s i) = -(lab ∘ epsilonPerm m s) i := by
  intro i
  cases s
  · exact hl i
  · change lab (Equiv.swap (mid m) (mid' m) i.rev) = -lab (Equiv.swap (mid m) (mid' m) i)
    rw [swap_rev]
    exact hl _

theorem epsilon_ad_diagonal (d : Coord m → K) :
    (evenModel m s K hp).full.ad (epsilon m s K) (Matrix.diagonal d) =
      Matrix.diagonal (d ∘ epsilonPerm m s) := by
  rw [RealReductiveGroup.ad_apply]
  change (reflection m s K).val * Matrix.diagonal d * ((reflection m s K)⁻¹).val = _
  suffices h : (reflection m s K).val * Matrix.diagonal d =
      Matrix.diagonal (d ∘ epsilonPerm m s) * (reflection m s K).val by
    rw [h, mul_assoc, Units.mul_inv, mul_one]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases s
  · by_cases h : i = j <;> simp [reflection, monomial_apply, epsilonPerm, h, mul_comm]
  · by_cases h : i = Equiv.swap (mid m) (mid' m) j <;>
      simp [reflection, swapMatrix, monomial_apply, epsilonPerm, h]

private theorem special_eq_of_regular
    {P Q : ParabolicPair (specialGroup _ (evenModel m s K hp) rfl)} (he : P.regular = Q.regular) :
    P = Q := by
  rw [← Grading.ofPair_pair P, ← Grading.ofPair_pair Q]
  apply congrArg Grading.pair
  unfold Grading.ofPair
  congr

/-- The action on the connected parabolic pair is the action on its grading labels. -/
theorem epsilon_specialFlag :
    epsilonPair m s K hp (specialFlag m s K hp lab hl).pair =
      (specialFlag m s K hp (lab ∘ epsilonPerm m s) (epsilonPerm_dual m s lab hl)).pair := by
  apply special_eq_of_regular m s K hp
  change (evenModel m s K hp).full.ad (epsilon m s K) (specialFlag m s K hp lab hl).pair.regular = _
  rw [FlagPair.regular, FlagPair.regular, epsilon_ad_diagonal]
  rfl

theorem epsilon_specialFlag_fixed (he : s = true → lab (mid m) = lab (mid' m)) :
    epsilonPair m s K hp (specialFlag m s K hp lab hl).pair = (specialFlag m s K hp lab hl).pair := by
  have e : lab ∘ epsilonPerm m s = lab := by
    cases s
    · rfl
    · exact funext (Equiv.apply_swap_eq_self (he rfl))
  rw [epsilon_specialFlag]
  apply special_eq_of_regular m s K hp
  rw [FlagPair.regular, FlagPair.regular, e]

section Residual

variable (hd : IsSelfDual lab) (hm : Monotone lab) (h : IsResidualPlane lab)

/-- On an ordered residual split plane the two exchanged zero axes are the middle ones. -/
def epsilonMiddlePlane (hd : IsSelfDual lab) (hm : Monotone lab) (h : IsResidualPlane lab) :
    ResidualPlane lab := by
  have he := residual_mid m lab h hd hm
  have hr := hd (mid m)
  rw [rev_mid] at hr
  have hz : lab (mid m) = 0 := by omega
  refine ⟨hd, mid m, by rw [rev_mid]; exact mid_ne_mid' _, hz, ?_⟩
  intro i hi
  rw [rev_mid]
  obtain ⟨a,b,_,_,_,hab⟩ := h
  have h₁ := hab (mid m) hz
  have h₂ := hab (mid' m) (he.symm.trans hz)
  have h₃ := hab i hi
  have hn := mid_ne_mid' m
  grind

include hm h in
theorem epsilon_residual_fixed :
    epsilonPair m true K hp (specialFlag m true K hp lab hd).pair =
      (specialFlag m true K hp lab hd).pair :=
  epsilon_specialFlag_fixed m true K hp lab hd (fun _ => residual_mid m lab h hd hm)

/-- The grading is fixed, but the split centre contains a nonzero anti-invariant direction. -/
theorem epsilon_residual_line :
    (epsilonMiddlePlane m lab hd hm h).direction K ≠ 0 ∧
    (epsilonMiddlePlane m lab hd hm h).direction K ∈ (specialFlag m true K hp lab hd).pair.splitPart ∧
    (evenModel m true K hp).full.ad (epsilon m true K) ((epsilonMiddlePlane m lab hd hm h).direction K) =
      -(epsilonMiddlePlane m lab hd hm h).direction K := by
  let D := epsilonMiddlePlane m lab hd hm h
  refine ⟨?_, D.direction_mem (specialLie m true K hp) rfl rfl rfl _, ?_⟩
  · intro e
    have he := Matrix.ext_iff.mpr e D.a D.a
    change D.direction K D.a D.a = (0 : K) at he
    simp [ResidualPlane.direction, ResidualPlane.weight, D.ne] at he
  · change (evenModel m true K hp).full.ad (epsilon m true K) (D.direction K) = -D.direction K
    rw [ResidualPlane.direction, epsilon_ad_diagonal, Matrix.diagonal_neg]
    congr 1
    funext i
    have he : epsilonPerm m true = Equiv.swap D.a D.a.rev := by
      change Equiv.swap (mid m) (mid' m) = Equiv.swap (mid m) (mid m).rev
      rw [rev_mid]
    simp only [Function.comp_apply, he, ResidualPlane.weight,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← neg_sub (if i = D.a then (1 : ℝ) else 0), map_neg]

end Residual
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
