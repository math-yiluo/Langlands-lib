import Langlands.Representation.NormalizedIntertwining.HolomorphyOnInversions

/-! # Cancellation of a common denominator factor in a normalized transposition -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis _root_.Polynomial RankinSelberg

set_option autoImplicit false

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local instance normalizationCancellationFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- In the cleared identity for the normalized transposition, a common factor of
the unnormalized denominator polynomial and the pair L-polynomial can be cancelled
at the relative spectral coordinate. -/
theorem normalizedSwap_regular_of_commonFactor
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n n' : ℕ} {hn : 0 < n} {hn' : 0 < n'}
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData (Shahidi.twoBlocks n n' hn hn'))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (s : Fin 2 → ℂ) (d : RegularFunction F.canonicalTopologicalData (Fin 2))
    (D H D' L' : ℂ[X]) :
    let T := F.canonicalTopologicalData
    let B := Shahidi.twoBlocks n n' hn hn'
    let σ := Equiv.swap (0 : Fin 2) 1
    let z := fun t : Fin 2 → ℂ => spectralPoint T.residueCardinality (t 0 - t 1)
    ∀ U : RationalFamily («T» := F.canonicalTopologicalData)
      (B := B) (B' := permutedShape B σ) («ι» := Fin 2)
      π (permutedBlocks (B := B) σ π) id (permutedParameter (B := B) σ),
      IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν (B := B) σ π U →
      IsInversionPairFactors.{uF, uV} F ψ ν (B := B) σ π L e →
      (∀ t, U.denAt t = regularEval T d t * D.eval (z t)) →
      D = H * D' → L 0 1 = H * L' →
      regularEval T d s ≠ 0 → D'.eval (z s) ≠ 0 →
      (L 0 1).eval (spectralPoint T.residueCardinality (1 + s 0 - s 1)) ≠ 0 →
      IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (B := B) σ π s := by
  intro T B σ z U hU hL hden hD hLfac hd hD' hshift
  let R := RegularFunction T (Fin 2)
  let x : R := evalRegular T (pairUniformizer T 0 1)
  let b : R := normalizingNumeratorRegular T σ L
  let eps : R := normalizingDenominatorRegular T σ (fun _ _ => 1) e
  let invDen : R := d * aeval x D'
  have hσ : permutationInversions 2 σ = {(0, 1)} := permutationInversions_swap_adjacent rfl
  have hx (t : Fin 2 → ℂ) : regularEval T x t = z t :=
    regularEval_pairUniformizer 0 1 t
  have hD₁ (t : Fin 2 → ℂ) :
      regularEval T invDen t = regularEval T d t * D'.eval (z t) := by
    dsimp only [invDen]
    rw [regularEval_mul, regularEval_aeval, hx]
  have hD₀ : regularEval T invDen s ≠ 0 := by
    rw [hD₁]
    exact mul_ne_zero hd hD'
  let A : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { U with den := invDen, den_ne_zero := ⟨s, hD₀⟩ }
  have hnum (t : Fin 2 → ℂ) :
      regularEval T b t = (L 0 1).eval (spectralPoint T.residueCardinality (1 + t 0 - t 1)) := by
    dsimp only [b]
    rw [regularEval_normalizingNumeratorRegular, normalizingNumerator, hσ, Finset.prod_singleton]
  have hdenFactor (t : Fin 2 → ℂ) :
      normalizingDenominator T σ L e t = (L 0 1).eval (z t) * regularEval T eps t := by
    dsimp only [eps]
    rw [regularEval_normalizingDenominatorRegular, normalizingDenominator,
      normalizingDenominator, hσ, Finset.prod_singleton, Finset.prod_singleton, eval_one, one_mul]
  have hb : ∃ t, regularEval T b t * A.denAt t ≠ 0 := by
    refine ⟨s, ?_⟩
    change regularEval T b s * regularEval T invDen s ≠ 0
    rw [hnum]
    exact mul_ne_zero hshift hD₀
  let a : R := aeval x L' * eps
  let P := A.scale a b hb
  refine ⟨P, ⟨L, e, U, hL, hU, ?_⟩, ?_⟩
  · intro t
    have ha : regularEval T a t = L'.eval (z t) * regularEval T eps t := by
      dsimp only [a]
      rw [regularEval_mul, regularEval_aeval, hx]
    change (_ * U.denAt t) • (A.scale a b hb).num t =
      ((A.scale a b hb).denAt t * _) • U.num t
    rw [RationalFamily.scale_num, RationalFamily.scale_denAt, ha, hden, hD, hdenFactor, hLfac,
      eval_mul, eval_mul, smul_smul]
    change (_ * _) • U.num t = ((regularEval T b t * regularEval T invDen t) * _) • U.num t
    rw [hD₁]
    dsimp only [b]
    rw [regularEval_normalizingNumeratorRegular]
    congr 1
    ring
  · change regularEval T b s * regularEval T invDen s ≠ 0
    rw [hnum]
    exact mul_ne_zero hshift hD₀

end Langlands.NormalizedIntertwining
