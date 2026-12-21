import Langlands.Stabilization.Local.WeightedCharacters.RankOne
import Langlands.Stabilization.Local.WeightedCharacters.Unramified

/-! # Holomorphy and tempered growth under unramified descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter
open MeasureTheory
open scoped SchwartzMap

universe u v w x y

section Blocks

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type y} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A block of opposite weights at one Levi. The imaginary axis is parametrized by
`axis`. A nonconstant rank-one block uses a unit coordinate of the relative line. -/
inductive WeightBlock {ι : Type w} (N : ι → ℕ) (axis : E →ₗ[ℝ] V) (A : Submodule ℝ E) where
  | base (h : A = ⊤)
  | absent (h : A ≠ ⊤)
  | line {m : ℕ} (D : Fin m → OppositeWeights ι N) (p : V →L[ℂ] ℂ) (q : E →ₗ[ℝ] ℝ)
      (hq : Function.Surjective q) (hk : q.ker = A)
      (hp : ∀ x, p (axis x) = q x * Complex.I)

variable {ι : Type w} {N : ι → ℕ} {axis : E →ₗ[ℝ] V} {A : Submodule ℝ E}

/-- Family normalization at the base, zero away from contributing lines. -/
def WeightBlock.value : WeightBlock N axis A → V → ℂ
  | .base _ => fun _ => 1
  | .absent _ => fun _ => 0
  | .line D p _ _ _ _ => fun z => rankOne D (p z)

/-- The rank-one analytic input of the growth lemma, in each scalar variable. -/
def WeightBlock.ScalarBounds : WeightBlock N axis A → Prop
  | .base _ | .absent _ => True
  | .line D _ _ _ _ _ => ∀ i, ∃ n, WeightedL1 volume
      (fun x : ℝ => (D i).regularPair (x * Complex.I)) n

end Blocks

namespace UnramifiedSystem

variable {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type v} (S : UnramifiedSystem T E Λ) {ι : Type w} {N : ι → ℕ} {I : Type x}
    {V : Type y} [NormedAddCommGroup V] [NormedSpace ℂ V] {axis : E →ₗ[ℝ] V}

/-- Evaluate the ordinary recursion on a decomposition with opposite weights grouped. -/
def character (B : I → ∀ l, WeightBlock N axis (S.a l)) (a : WeightTree I)
    (l : Λ) (z : V) : ℂ := S.ordinary (fun i j => (B i j).value z) a l

end UnramifiedSystem

/-- The growth lemma of Mœglin–Waldspurger X.4.1, pp. 1182–1183, reduced to the
bounds for individual symmetric derivatives. Identify the full imaginary parameter
space with `E` using the Euclidean structure, so that `aM = ⊤`. -/
def UnramifiedGrowthStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] {T : Subgroup Z}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Λ : Type v} (S : UnramifiedSystem T E Λ), S.aM = ⊤ →
    (∀ l (b : ↥(S.pairs l)), S.a l ≤ S.a b.val.1 ∧ S.a l ≤ S.a b.val.2) →
    ∀ {ι : Type w} {N : ι → ℕ}, (∀ i, 1 < N i) →
    ∀ {I : Type x} {V : Type y} [NormedAddCommGroup V] [NormedSpace ℂ V]
      {axis : E →ₗ[ℝ] V} (B : I → ∀ l, WeightBlock N axis (S.a l)),
      (∀ i l, (B i l).ScalarBounds) →
    ∀ (a : WeightTree I) (l : Λ),
      let r := S.character B a l
      (∀ x : E, AnalyticAt ℂ r (axis x)) ∧
      (∀ (x : E) (v : S.a l), r (axis (x + v)) = r (axis x)) ∧
      (∃ n, WeightedL1 μ (r ∘ axis) n) ∧
      ∃ P : 𝓢(E, ℂ) →L[ℂ] ℂ, ∀ f, P f = ∫ x, r (axis x) * f x ∂μ

end Langlands.Stabilization.Local.WeightedCharacters
