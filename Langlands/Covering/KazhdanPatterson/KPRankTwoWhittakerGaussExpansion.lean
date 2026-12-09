import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerCoefficient
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletSeries
import Langlands.Global.AdelicCoordinateInclusions

/-! # The finite Whittaker expression in terms of Gauss sums -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K]
  {n : ℕ} [NeZero n]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K)
local notation "proj" => kpNumberFieldAdelicProjection
    (K := K) (n := n) (r := 2) (A := rootsOfUnity n K)

/-- The support condition `X ∈ 𝔄⁻¹ 𝔇(e₀)⁻¹` expressed at each finite place.
    Locally `X 𝔄 O_v` is in the additive conductor lattice. -/
def IsKPRankTwoGaussArgument
    (ψ : AddChar (Adeles K) Circle) (𝔄 : Ideal (𝓞 K)) (X : K) : Prop :=
  ∀ (v : FinitePlace K) (a : 𝔄) (y : v.adicCompletionIntegers K),
    ψ (HeckeFunctionalEquation.finiteAdditiveInclusion K v
      (algebraMap K (FiniteCompletion K v) (X * ((a : 𝓞 K) : K)) * y)) = 1

/-- The identity of Theorem II.3.3, for the supplied character and local
    factors. The rational translate is the diagonal with entries `t` and root
    ratio `X`. The multiplier uses the infinite part of `ʷ⁰ω μ` at that translate. -/
def HasKPRankTwoWhittakerGaussExpansion (D : Datum)
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, proj D (lift γ) = AdelicGL.rational K 2 γ})
    (hζ : (primitiveRoots n K).Nonempty) (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (𝔄 : Ideal (𝓞 K)) (S : Finset (FinitePlace K))
    (t : Fin 2 → Kˣ) (χ : HeckeCharacter K)
    (infiniteWeight : (Fin 2 → Kˣ) → ℂ)
    (localIntegral : (Fin 2 → Kˣ) → FinitePlace K → ℂ) (weylInfiniteWeight : ℂˣ)
    (φ : KPGaussSeriesCharacter K S n) (χφ : {χ : HeckeCharacter K // φ.IsHeckeExtension χ}) :
    Prop :=
  let X : K := (t 0 : K) / (t 1 : K)
  let Ψ := kpRankTwoFiniteWhittakerCoefficient (K := K) (n := n) (A := rootsOfUnity n K)
    D σ χ infiniteWeight localIntegral
  let scalar : ℂ := ((kpGaussModulusUnits (K := K) S n).index : ℂ) *
    (Ideal.absNorm 𝔄 : ℂ)⁻¹ * (Real.sqrt ((NumberField.discr K).natAbs : ℝ) : ℂ)⁻¹ *
    (weylInfiniteWeight : ℂ)⁻¹
  (IsKPRankTwoGaussArgument ψ 𝔄 X →
    ∃ hX : X ∈ R[S], ∀ T : KPGaussRepresentativeFamily ψ S n ⟨X, hX⟩,
      Ψ = scalar * kpGaussDirichletSeries hζ ε⁻¹ ψ ⟨X, hX⟩ φ T χφ) ∧
  (¬ IsKPRankTwoGaussArgument ψ 𝔄 X → Ψ = 0)

end Langlands.KazhdanPatterson
