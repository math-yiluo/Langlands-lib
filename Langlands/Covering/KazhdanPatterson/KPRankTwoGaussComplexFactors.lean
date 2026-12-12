import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussComplexWeights

/-! # The two diagonal weights of a complex Jacquet factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField _root_.MeasureTheory KTheory
open Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open GeneralLinear (permutation transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "w₀" => permutation 2 ℂ Fin.revPerm
local notation "N" => transvectionUnit (0 : Fin 2) 1 (by decide)

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  (S : Finset (Langlands.Global.FinitePlace K))
  (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)

local notation "E[" p "]" => NormalizedTwoCocycle.Extension (D.localCocycle (Sum.inr p))
local notation "B[" p "]" => kpRankTwoWhittakerLocalWeight D S hB ωStar (Sum.inr p)

/-- The right diagonal contributes the weight at its Weyl conjugate and the complex
Haar Jacobian. -/
def kpRankTwoGaussComplexWeylWeight (p : InfinitePlace K) (w h : E[p]) (a : ℂˣ) : ℂ :=
  B[p] (w * h * w⁻¹) * ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ)

variable (j : KPComplexPlaceLiftFamily D)
  (hsec : ∀ p g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex p) 2
    (projection (D.localCocycle (.inr p)) (j p g)) = g)

local notation "s[" p "]" => MonoidHom.comp (D.localEmbedding (Sum.inr p)) (j p)
local notation "δ[" p "]" => kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex p)
  (s[p]) (projection_localEmbedding_kpComplexSplitting (j := j) hsec p)

omit [IsTotallyComplex K] [NeZero n] in
private theorem complexWeylConjugate_diagonal (p : InfinitePlace K)
    (J : E[p] ≃* rootsOfUnity n K × G) (w h : E[p]) (a : ℂˣ)
    (hw : J w = (1, w₀)) (hh : (J h).2 = diagonalUnits (![a, 1] : Fin 2 → ℂˣ)) :
    J (w * h * w⁻¹) = ((J h).1, diagonalUnits (![1, a] : Fin 2 → ℂˣ)) := by
  have hperm : (fun i => (![a, 1] : Fin 2 → ℂˣ) (Fin.revPerm⁻¹ i)) = ![1, a] := by
    funext i
    fin_cases i <;> rfl
  rw [map_mul, map_mul, map_inv, hw]
  apply Prod.ext
  · simp only [Prod.fst_mul, Prod.fst_inv, one_mul, inv_one, mul_one]
  · simp only [Prod.snd_mul, Prod.snd_inv, hh]
    rw [GeneralLinear.permutation_mul_diagonalUnits, hperm, mul_inv_cancel_right]

/-- In the translated Jacquet integral the left diagonal supplies the local weight of
`η`. The right diagonal supplies the Weyl weight, and the remaining integral has the
translated additive phase. -/
theorem kpRankTwoGaussComplexJacquetIntegral_eq_weights
    (ε : rootsOfUnity n K →* ℂˣ)
    (hε : ∀ (b : rootsOfUnity n K)
      (hb : inl D.cocycle b ∈ kpRankTwoWhittakerAdelicTorus D S), ωStar ⟨_, hb⟩ = ε b)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (ν : Fin 2 → ℂ)
    (hle : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hω : ∀ m : kpPowerCenterPreimage D 0, ωStar ⟨m, hle m.2⟩ = kpEisensteinTwist D 0 ν ω m)
    (p : InfinitePlace K) [MeasurableSpace p.Completion]
    (J : E[p] ≃* rootsOfUnity n K × G)
    (hJcoeff : ∀ b, J (inl (D.localCocycle (.inr p)) b) = (b, 1))
    (hJsplit : ∀ g, J (j p g) = (1, g))
    (k : Fin 2 → ℤ) (e : Fin 2 → ℂ)
    (hdiag : ∀ d : Fin 2 → ℂˣ, (ω (δ[p] d) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (d i))
    (ec : p.Completion ≃+* ℂ) (hec : MeasurableEmbedding ec.symm)
    (ψ : AddChar p.Completion Circle) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (u : Multiplicative p.Completion →* E[p]) (η w h : E[p])
    {F : G → ℂ} (hF : F ∈ principalSeries ℂ 2 (kpComplexCharacterFamily k (e + ν)))
    (d : Fin 2 → ℂˣ) (a : ℂˣ)
    (hu : ∀ x : p.Completion, J (u (Multiplicative.ofAdd x)) = (1, N (ec x)))
    (hw : J w = (1, w₀)) (hη : (J η).2 = diagonalUnits d)
    (hh : (J h).2 = diagonalUnits (![a, 1] : Fin 2 → ℂˣ)) :
    kpRankTwoWhittakerLocalJacquetIntegral u ψ (μ.map ec.symm)
        (kpRankTwoGaussComplexCoverSection J ε F) η w h =
      B[p] η * kpRankTwoGaussComplexWeylWeight D S hB ωStar p w h a *
        kpRankTwoGaussComplexJacquetIntegral μ (kpRankTwoGaussComplexPhase ec ψ a) F := by
  have hconj := complexWeylConjugate_diagonal D p J w h a hw hh
  have hleft := kpRankTwoGaussComplexWeight_eq D S hB ωStar j hsec ε hε ω ν hle hω
    p J hJcoeff hJsplit k e hdiag η d hη
  have hright := kpRankTwoGaussComplexWeight_eq D S hB ωStar j hsec ε hε ω ν hle hω
    p J hJcoeff hJsplit k e hdiag (w * h * w⁻¹) ![1, a] (congrArg Prod.snd hconj)
  rw [kpRankTwoGaussComplexCoverJacquetIntegral_translate J ε ec hec ψ μ u η w h hF d a hu hw hη hh,
    ← hleft, kpRankTwoGaussComplexWeylWeight, hright, congrArg Prod.fst hconj]

end Langlands.KazhdanPatterson
