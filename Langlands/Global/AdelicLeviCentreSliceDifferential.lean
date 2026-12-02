import Langlands.Automorphic.GroupSchemeEnvelopingCenterConjugationProof
import Langlands.Global.AdelicLeviCenterRestrictionUniform

/-! # The centre differential on a Levi slice

Interpreting the derivative by a central operator through left Levi increments
gives its usual right enveloping action along each Levi slice. The assignment
through left increments preserves covariance under a commuting left action
and invariance under a subgroup normalized by the increments.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Geometry.Manifold
  Langlands.Automorphic.GroupSchemeFunctions InfiniteAdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d M.X.hom)
  (hcalc : AdelicDifferentialCommutator F M hsmooth)
  {A : Type v} [Group A]

local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "I" => InfinitePlotSmoothFunctions F M
local notation "Z" => AdelicEnvelopingCenter F M hsmooth
local notation "Dc" => plotSmoothCenterAction F M hsmooth hcalc

/-- The value of the centre differential is obtained on the infinite Levi fibre
through each point, by evaluation at the identity of the fibre. -/
def HasLeviCentreLeftAction (j : M∞ →* A) (z : Z) (f df : A → ℂ) : Prop :=
  ∀ x : A, ∃ h : (fun m => f (j m * x)) ∈ I, df x = (Dc z ⟨_, h⟩).val 1

variable {hsmooth hcalc} {j : InfiniteAdelicGroupPoints F M →* A}
  {z : AdelicEnvelopingCenter F M hsmooth} {f df : A → ℂ}

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The left-increment formula agrees with the right centre differential along a fixed slice. -/
theorem HasLeviCentreLeftAction.slice (h : HasLeviCentreLeftAction hsmooth hcalc j z f df)
    (hM : IsConnectedReductive M) (x : A) (m : M∞)
    (hx : (fun u => f (j u * x)) ∈ I) :
    df (j m * x) = (Dc z ⟨_, hx⟩).val m := by
  obtain ⟨hmx, hval⟩ := h (j m * x)
  let g : I := ⟨_, hx⟩
  let g' : I := ⟨_, hmx⟩
  change df (j m * x) = (Dc z g).val m
  calc
    _ = (Dc z g').val 1 := hval
    _ = (Dc z g).val m := by
      have hcomm := congrArg (fun v : I => v.val 1)
        (plotSmoothRightAction_center hsmooth hcalc adelicEnvelopingCenterConjugation hM m z g)
      change (Dc z g).val (1 * m) = _ at hcomm
      rw [one_mul] at hcomm
      refine Eq.trans ?_ hcomm.symm
      apply congrArg (fun v : I => (Dc z v).val 1)
      apply Subtype.ext
      funext u
      change f (j u * (j m * x)) = f (j (u * m) * x)
      rw [map_mul, mul_assoc]

/-- Covariance under left multiplication by an element commuting with the
infinite Levi persists under the centre differential. -/
theorem HasLeviCentreLeftAction.commuting_mul (h : HasLeviCentreLeftAction hsmooth hcalc j z f df)
    (a : A) (ha : ∀ m : M∞, Commute (j m) a)
    (c : ℂ) (hc : ∀ x, f (a * x) = c * f x) (x : A) :
    df (a * x) = c * df x := by
  obtain ⟨hx, hval⟩ := h x
  obtain ⟨hax, hval'⟩ := h (a * x)
  let g : I := ⟨_, hx⟩
  let g' : I := ⟨_, hax⟩
  have hg : g' = c • g := by
    apply Subtype.ext
    funext u
    change f (j u * (a * x)) = c * f (j u * x)
    rw [← mul_assoc, (ha u).eq, mul_assoc, hc]
  change df x = (Dc z g).val 1 at hval
  change df (a * x) = (Dc z g').val 1 at hval'
  rw [hval', hval, hg, map_smul]
  rfl

/-- Invariance under a normalized subgroup, such as the outer unipotent radical
of a standard parabolic, persists under the centre differential. -/
theorem HasLeviCentreLeftAction.invariant_mul (h : HasLeviCentreLeftAction hsmooth hcalc j z f df)
    (N : Subgroup A) (hnorm : ∀ m : M∞, ∀ n ∈ N, j m * n * (j m)⁻¹ ∈ N)
    (hf : ∀ n ∈ N, ∀ x, f (n * x) = f x) :
    ∀ n ∈ N, ∀ x, df (n * x) = df x := by
  intro n hn x
  obtain ⟨hx, hval⟩ := h x
  obtain ⟨hnx, hval'⟩ := h (n * x)
  let g : I := ⟨_, hx⟩
  let g' : I := ⟨_, hnx⟩
  have hg : g' = g := by
    apply Subtype.ext
    funext u
    change f (j u * (n * x)) = f (j u * x)
    have he : j u * (n * x) = (j u * n * (j u)⁻¹) * (j u * x) := by group
    rw [he, hf _ (hnorm u n hn)]
  change df x = (Dc z g).val 1 at hval
  change df (n * x) = (Dc z g').val 1 at hval'
  rw [hval', hval, hg]

variable (hsmooth hcalc)

/-- The identification of left increments and right centre differentiation on a
Levi slice, together with preservation of left covariance. -/
def LeviCentreSliceDifferentialStatement : Prop :=
  ∀ (j : M∞ →* A) (z : Z) (f df : A → ℂ),
    HasLeviCentreLeftAction hsmooth hcalc j z f df →
    (IsConnectedReductive M → ∀ (x : A) (m : M∞)
      (hx : (fun u => f (j u * x)) ∈ I), df (j m * x) = (Dc z ⟨_, hx⟩).val m) ∧
    (∀ a : A, (∀ m : M∞, Commute (j m) a) →
      ∀ c : ℂ, (∀ x, f (a * x) = c * f x) → ∀ x, df (a * x) = c * df x) ∧
    (∀ N : Subgroup A, (∀ m : M∞, ∀ n ∈ N, j m * n * (j m)⁻¹ ∈ N) →
      (∀ n ∈ N, ∀ x, f (n * x) = f x) → ∀ n ∈ N, ∀ x, df (n * x) = df x)

theorem leviCentreSliceDifferential : LeviCentreSliceDifferentialStatement (A := A) hsmooth hcalc := by
  intro j z f df h
  exact ⟨h.slice, h.commuting_mul, h.invariant_mul⟩

end Langlands.Global
