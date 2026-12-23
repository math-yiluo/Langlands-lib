import Langlands.Stabilization.Local.WeightedReal.WeightedBlockTrace
import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! # The operator family of a regular inducing parameter -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open scoped Topology ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

namespace RegularWeight

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : Finset E) (a : Submodule ℝ E)
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, NormedSpace ℂ (K S)]
  (J : ∀ S, StrongDual ℝ a → H →L[ℂ] K S) (J' : ∀ S, StrongDual ℝ a → K S →L[ℂ] H)

/-- The composite of a standard intertwiner and its opposite, equal to the inverse µ-factor. -/
def product (S : Finset E) (Λ : StrongDual ℝ a) : H →L[ℂ] H :=
  (J' S Λ).comp (J S Λ)

/-- At regular parameters adjacent forward operators differ by a fixed left factor
on their wall, and their products with the opposite operators by a fixed right factor. -/
structure RegularData : Prop where
  base : ∀ S ∈ parabolics R a, (J S 0).IsInvertible ∧ IsUnit (product a J J' S 0)
  smooth : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a,
    ContDiffAt ℝ ∞ (J S) Λ ∧ ContDiffAt ℝ ∞ (J' S) Λ
  walls : ∃ D ∈ 𝓝 (0 : StrongDual ℝ a),
    ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S T v →
    ∃ (A : K S ≃L[ℂ] K T) (C : (H →L[ℂ] H)ˣ), ∀ Λ ∈ D, Λ v = 0 →
      J T Λ = A.toContinuousLinearMap.comp (J S Λ) ∧
      product a J J' T Λ = product a J J' S Λ * (C : H →L[ℂ] H)

/-- The chamber operator of Waldspurger §2.7, including the half shift of µ. -/
def chamber (S : Finset E) (Λ : StrongDual ℝ a) : H →L[ℂ] H :=
  (product a J J' S 0 * Ring.inverse (product a J J' S ((2 : ℝ)⁻¹ • Λ))) *
    ((J S 0).inverse.comp (J S Λ))

/-- Norm limit through the common nonvanishing locus of the chamber denominators. -/
def weight : H →L[ℂ] H :=
  limUnder (𝓝[BanachWeight.regular R a] 0) (BanachWeight.weightedSum R a (chamber a J J'))

end RegularWeight

open RegularWeight BanachWeight in
/-- Construction of the weight and its trace on a finite block, with equivariance
for endomorphisms intertwined in both directions. -/
def RegularWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, NormedSpace ℂ (K S)]
    (J : ∀ S, StrongDual ℝ a → H →L[ℂ] K S) (J' : ∀ S, StrongDual ℝ a → K S →L[ℂ] H),
    RegularData R a J J' →
    let M := chamber a J J'
    let W := RegularWeight.weight R a J J'
    (∀ S ∈ parabolics R a, M S 0 = 1) ∧ SmoothGerm R a M ∧
    (∃ F : StrongDual ℝ a → H →L[ℂ] H, ContDiff ℝ ∞ F ∧ F 0 = W ∧
      F =ᶠ[𝓝[regular R a] 0] weightedSum R a M) ∧
    Tendsto (weightedSum R a M) (𝓝[regular R a] 0) (𝓝 W) ∧
    (∀ U : H →L[ℂ] H, HasWeight R a (fun S Λ => weightedBlock (M S Λ) U) (weightedBlock W U)) ∧
    ∀ (B : H →L[ℂ] H) (B' : ∀ S, K S →L[ℂ] K S),
      (∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a,
        (J S Λ).comp B = (B' S).comp (J S Λ) ∧
        (J' S Λ).comp (B' S) = B.comp (J' S Λ)) → Commute W B

end Langlands.Stabilization.Local.WeightedReal
