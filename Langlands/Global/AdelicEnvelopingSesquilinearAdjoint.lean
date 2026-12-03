import Langlands.Global.AdelicNormOneEnvelopingAdjoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Enveloping adjunction from the real directional identities -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter NumberField Set
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Classical Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold Langlands.Archimedean.InfinitesimalCharacter

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "W" => smoothModel F d
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "IG" => 𝓘(ℝ, W)
local notation "LieG" => GroupLieAlgebra IG G∞
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "adj" => adelicEnvelopingAdjoint hsmooth
local notation "word" => adelicDirectionalWordEnveloping hsmooth

private theorem adjoint_mul_equation (a b : U) : adj (a * b) = adj b * adj a := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  exact Algebra.complexifiedEnvelopingAdjoint_mul LieG a b

private theorem directionalWord_cons (X : W) (w : List W) : word (X :: w) = word [X] * word w := by
  let := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let X' := UniversalEnvelopingAlgebra.ι ℂ (L := ℂ ⊗[ℝ] LieG) ((1 : ℂ) ⊗ₜ[ℝ] (X : LieG))
  change X' * word w = (X' * 1) * word w
  rw [mul_one]

/-- In a sesquilinear pairing on two enveloping algebra variables, moving
each real directional operator across with a minus sign implies the
adjunction identity for every enveloping operator. -/
def AdelicEnvelopingSesquilinearAdjointStatement : Prop :=
  ∀ B : U →ₗ[ℂ] (U →ₛₗ[starRingEnd ℂ] ℂ),
    (∀ (X : W) (a b : U), B (word [X] * a) b = B a (-(word [X]) * b)) →
    ∀ a b c : U, B (a * b) c = B b (adj a * c)

set_option maxHeartbeats 2600000 in
theorem adelicEnvelopingSesquilinearAdjoint :
    AdelicEnvelopingSesquilinearAdjointStatement hsmooth := by
  intro B hstep
  have hOne : adj 1 = 1 := by
    have h := adelicEnvelopingAdjoint_word hsmooth ([] : List W)
    change adj 1 = (-1 : ℂ) ^ 0 • (1 : U) at h
    simpa only [pow_zero, one_smul] using h
  have hSingle (X : W) : adj (word [X]) = -(word [X]) := by
    simpa only [List.length_singleton, List.reverse_singleton, pow_one, neg_one_smul] using
      adelicEnvelopingAdjoint_word hsmooth [X]
  have hWord (w : List W) : ∀ b c : U, B (word w * b) c = B b (adj (word w) * c) := by
    induction w with
    | nil =>
      intro b c
      change B (1 * b) c = B b (adj 1 * c)
      rw [hOne, one_mul, one_mul]
    | cons X w ih =>
      intro b c
      rw [directionalWord_cons hsmooth X w, mul_assoc, hstep X, ih,
        adjoint_mul_equation hsmooth, hSingle, mul_assoc]
  intro a
  have ha : a ∈ Submodule.span ℂ (range word) := by
    rw [span_adelicDirectionalWordEnveloping]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    exact hWord w
  | zero =>
    intro b c
    simp only [zero_mul, map_zero, LinearMap.zero_apply]
  | add a a' _ _ ha ha' =>
    intro b c
    simp only [add_mul, map_add, LinearMap.add_apply, ha b c, ha' b c]
  | smul s a _ ha =>
    intro b c
    simp only [map_smulₛₗ, smul_mul_assoc, LinearMap.smul_apply, ha b c,
      RingHom.id_apply, starRingEnd_apply, star_star]

set_option maxHeartbeats 1300000 in
/-- A fixed finite linear combination of sesquilinear pairings satisfies
enveloping adjunction if the sampled translates are locally constant
and their derivatives are the two directional pairings. -/
theorem adelicEnvelopingSesquilinearAdjoint_of_sampledTranslation
    {I : Type*} [Fintype I] (w : I → ℂ)
    (B : I → U →ₗ[ℂ] (U →ₛₗ[starRingEnd ℂ] ℂ))
    (trans : W → U → U → ℝ → I → ℂ)
    (hloc : ∀ X a b,
      (fun t => ∑ j : I, w j * trans X a b t j) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => ∑ j : I, w j * trans X a b 0 j)
    (hder : ∀ X a b j, HasDerivAt (fun t => trans X a b t j)
      (B j (word [X] * a) b + B j a (word [X] * b)) 0)
    (z a b : U) :
    (∑ j, w j * B j (z * a) b) = ∑ j, w j * B j a (adj z * b) := by
  let C := ∑ j, w j • B j
  have hC (a b : U) : C a b = ∑ j, w j * B j a b := by
    simp only [C, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hskew (X : W) (a b : U) : C (word [X] * a) b = C a (-(word [X]) * b) := by
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset I)) (fun j _ =>
      (hder X a b j).const_mul (w j))
    have h₀ := (hasDerivAt_const (0 : ℝ) (∑ j : I, w j * trans X a b 0 j)).congr_of_eventuallyEq
      (hloc X a b)
    have hz := h.unique h₀
    simp only [mul_add, Finset.sum_add_distrib] at hz
    rw [neg_mul, map_neg, hC, hC]
    exact eq_neg_of_add_eq_zero_left hz
  have h := adelicEnvelopingSesquilinearAdjoint hsmooth C hskew z a b
  simpa only [hC] using h

end Langlands.Global
