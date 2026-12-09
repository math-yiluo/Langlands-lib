import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletSeries

/-! # The initial domain of the rank-two Dirichlet series -/

noncomputable section

set_option autoImplicit false

open Langlands.Global
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The product of normalized absolute values at `S` and infinity, as on p. 132. -/
def kpGaussLocalAbsoluteValue (a : KPGaussLocalPowerGroup K S n) : ℝ := by
  classical
  exact (∏ v : ↥S, ‖((a.1 v).val : FiniteCompletion K v.val)‖) *
    (∏ w : InfinitePlace K, ‖((a.2 w).val : InfiniteCompletion K w)‖ ^ w.mult)

/-- The absolute-value exponent `σ(φ)` on p. 132. -/
def KPGaussSeriesCharacter.HasAbsoluteExponent (φ : KPGaussSeriesCharacter K S n)
    (σ : ℝ) : Prop :=
  ∀ a : KPGaussLocalPowerGroup K S n,
    ‖(φ.localCharacter a : ℂ)‖ = Real.rpow (kpGaussLocalAbsoluteValue a) (-σ)

/-- Existence and uniqueness of the exponent and of the Hecke extension in
    §II.3, and absolute convergence of the Gauss sum series for `σ(φ) > 3/2`. -/
def KPRankTwoGaussDirichletConvergenceStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (S : Finset (FinitePlace K))
    [IsPrincipalIdealRing R[K, S]],
    (∀ v : FinitePlace K, v ∉ S → Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) →
    ∀ φ : KPGaussSeriesCharacter K S n,
      (∃! σ : ℝ, φ.HasAbsoluteExponent σ) ∧ (∃! χ : HeckeCharacter K, φ.IsHeckeExtension χ) ∧
      ∀ (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
      ∀ (ψ : AddChar (Adeles K) Circle), IsKPRankTwoGaussAdditiveCharacter ψ S →
      ∀ (X : R[K, S]), X ≠ 0 →
      ∀ (T : KPGaussRepresentativeFamily ψ S n X) (σ : ℝ),
        φ.HasAbsoluteExponent σ → (3 : ℝ) / 2 < σ →
          Summable fun c => ‖kpGaussDirichletTerm hζ ε ψ X φ T c‖

end Langlands.KazhdanPatterson
