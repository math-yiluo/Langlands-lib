import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizedPresentation
import Langlands.Representation.NormalizedIntertwining.AdjacentSliceTransport

/-! # Lifting a normalized adjacent slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel Plancherel.UnramifiedOperatorFamily
open scoped Polynomial _root_.Topology

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {i j : Fin B.length}

namespace RationalFamily

variable (Q : RationalFamily π (permutedBlocks (Equiv.swap i j) π) (adjacentSlice i)
  (fun z => permutedParameter (Equiv.swap i j) (adjacentSlice i z)))
  (P₀ : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
    (permutedParameter (Equiv.swap i j)))
  {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}

/-- The everywhere-cleared normalization identity on the active slice of an adjacent
exchange, for a specified unnormalized presentation and pair factors. -/
def IsAdjacentSliceNormalization (L : Fin B.length → Fin B.length → ℂ[X])
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ) : Prop :=
  ∀ z,
    let t := adjacentSlice i z
    (normalizingNumerator T (Equiv.swap i j) L t * P₀.denAt t) • Q.num z =
      (Q.denAt z * normalizingDenominator T (Equiv.swap i j) L e t) • P₀.num t

private theorem index_ne (hij : j.val = i.val + 1) : i ≠ j := by
  intro h
  subst j
  omega

private theorem eventually_regular_nonzero {ι : Type} [Fintype ι] (d : RegularFunction T ι)
    {s₀ : ι → ℂ} (h : regularEval T d s₀ ≠ 0) :
    ∀ᶠ s in 𝓝 s₀, regularEval T d s ≠ 0 := by
  have ho : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  exact (ho.preimage (continuousOn_univ.mp (analyticOnNhd_regularEval T d).continuousOn)).mem_nhds h

set_option maxHeartbeats 800000 in
private theorem adjacentNormalizedSlice_chart [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : j.val = i.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀)
    (hQ : Q.IsAdjacentSliceNormalization P₀ L e)
    {u : Fin B.length → ℂ} (f : induced T B π u) (s : Fin B.length → ℂ) :
    let z := adjacentDifference i j s
    (normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s) •
        Q.chartNumerator (parameterPoint T z) (compactRestriction f) =
      (Q.denAt z * normalizingDenominator T (Equiv.swap i j) L e s) •
        P₀.chartNumerator (parameterPoint T s) (compactRestriction f) := by
  let := T.topology
  let restrict := pullbackRegularParameter (adjacentSliceCoordinates T i)
    (adjacentSliceCoordinates_kernel T i)
  let lift := pullbackRegularParameter (adjacentDifferenceCoordinates T i j)
    (adjacentDifferenceCoordinates_kernel T i j)
  let ratio := pullbackParameterCharacter (adjacentDifferenceCoordinates T i j)
    (adjacentDifferenceCoordinates_kernel T i j)
  let b₁ := adjacentRegularNormalizingNumerator T i j (L i j) * P₀.den
  let b₂ := lift Q.den * adjacentRegularNormalizingDenominator T i j (L i j) (e i j)
  let v := compactRestriction f
  let lhs (χ : ParameterCharacter T (Fin B.length)) := b₁.val χ • Q.chartNumerator (ratio χ) v
  let rhs (χ : ParameterCharacter T (Fin B.length)) := b₂.val χ • P₀.chartNumerator χ v
  have hl : IsPolynomialOn Set.univ (fun χ => lhs χ.val) :=
    ((isPolynomialOperatorOn_pullbackParameter (adjacentDifferenceCoordinates T i j)
      (adjacentDifferenceCoordinates_kernel T i j) Q.chartNumerator_polynomial) v).regular_smul b₁
  have hr : IsPolynomialOn Set.univ (fun χ => rhs χ.val) :=
    (P₀.chartNumerator_polynomial v).regular_smul b₂
  have hl_at (s : Fin B.length → ℂ) : lhs (parameterPoint T s) =
      (normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s) •
        Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) v := by
    change (regularEval T (adjacentRegularNormalizingNumerator T i j (L i j)) s * P₀.denAt s) •
      Q.chartNumerator (ratio (parameterPoint T s)) v = _
    rw [regularEval_adjacentRegularNormalizingNumerator hij L,
      show ratio (parameterPoint T s) = parameterPoint T (adjacentDifference i j s) from
        pullbackParameterCharacter_adjacentDifference T (index_ne hij) s]
  have hr_at (s : Fin B.length → ℂ) : rhs (parameterPoint T s) =
      (Q.denAt (adjacentDifference i j s) * normalizingDenominator T (Equiv.swap i j) L e s) •
        P₀.chartNumerator (parameterPoint T s) v := by
    change ((lift Q.den).val (parameterPoint T s) *
      regularEval T (adjacentRegularNormalizingDenominator T i j (L i j) (e i j)) s) •
        P₀.chartNumerator (parameterPoint T s) v = _
    rw [regularEval_adjacentRegularNormalizingDenominator hij L e]
    congr 1
    rw [show (lift Q.den).val (parameterPoint T s) = Q.denAt (adjacentDifference i j s) by
      simp only [lift, pullbackRegularParameter_apply,
        pullbackParameterCharacter_adjacentDifference T (index_ne hij), denAt, regularEval]]
  obtain ⟨z₀, hz₀⟩ := P₀.exists_isRegularAt_adjacentSlice hij hP
  let s₀ := adjacentSlice i z₀
  have hd_at (s : Fin B.length → ℂ) :
      regularEval T (lift (restrict P₀.den)) s =
        P₀.denAt (adjacentSlice i (adjacentDifference i j s)) := by
    simp only [regularEval, lift, restrict, pullbackRegularParameter_apply, denAt,
      pullbackParameterCharacter_adjacentDifference T (index_ne hij),
      pullbackParameterCharacter_adjacentSlice]
  have hd : regularEval T (lift (restrict P₀.den)) s₀ ≠ 0 := by
    rw [hd_at, show adjacentDifference i j s₀ = z₀ from adjacentDifference_slice (index_ne hij) z₀]
    exact hz₀
  have hloc : (fun s => lhs (parameterPoint T s)) =ᶠ[𝓝 s₀] fun s => rhs (parameterPoint T s) := by
    filter_upwards [eventually_regular_nonzero _ hd] with s hs
    rw [hd_at] at hs
    rw [hl_at, hr_at]
    let z := adjacentDifference i j s
    let t := adjacentSlice i z
    have hdiff : t i - t j = s i - s j := congrFun (adjacentDifference_slice (index_ne hij) z) ()
    have hn : normalizingNumerator T (Equiv.swap i j) L t =
        normalizingNumerator T (Equiv.swap i j) L s := by
      simp only [normalizingNumerator_adjacentSwap T hij.symm, hdiff]
    have hm : normalizingDenominator T (Equiv.swap i j) L e t =
        normalizingDenominator T (Equiv.swap i j) L e s := by
      simp only [normalizingDenominator_adjacentSwap T hij.symm, hdiff]
    let fₜ := extendParameter f t
    have hq := congrArg (fun (A : InducedMap T B π t (permutedBlocks (Equiv.swap i j) π)
        (permutedParameter (Equiv.swap i j) t)) => compactRestriction (A fₜ)) (hQ z)
    change compactRestriction (((normalizingNumerator T (Equiv.swap i j) L t * P₀.denAt t) •
      Q.num z) fₜ) = compactRestriction (((Q.denAt z *
        normalizingDenominator T (Equiv.swap i j) L e t) • P₀.num t) fₜ) at hq
    simp only [Representation.IntertwiningMap.smul_apply, map_smul, Q.chart, P₀.chart,
      show compactRestriction fₜ = v from compactRestriction_extendParameter f t, hn, hm] at hq
    let n := normalizingNumerator T (Equiv.swap i j) L s
    let d := Q.denAt z * normalizingDenominator T (Equiv.swap i j) L e s
    let q := Q.chartNumerator (parameterPoint T z) v
    let cₛ := P₀.chartNumerator (parameterPoint T s) v
    let cₜ := P₀.chartNumerator (parameterPoint T t) v
    change (n * P₀.denAt t) • q = d • cₜ at hq
    have hp : P₀.denAt t • cₛ = P₀.denAt s • cₜ := P₀.adjacentSlice_cleared hBorel hij hP f s
    change (n * P₀.denAt s) • q = d • cₛ
    apply (smul_right_injective _ hs)
    calc
      P₀.denAt t • ((n * P₀.denAt s) • q) =
          P₀.denAt s • ((n * P₀.denAt t) • q) := by
        simp only [smul_smul]
        congr 1
        ring
      _ = P₀.denAt s • (d • cₜ) := congrArg (P₀.denAt s • ·) hq
      _ = d • (P₀.denAt s • cₜ) := smul_comm _ _ _
      _ = d • (P₀.denAt t • cₛ) := congrArg (d • ·) hp.symm
      _ = P₀.denAt t • (d • cₛ) := smul_comm _ _ _
  exact (hl_at s).symm.trans ((polynomial_eq_at_parameters_of_eventuallyEq
    (f := lhs) (g := rhs) hl hr hloc s).trans (hr_at s))

set_option maxHeartbeats 800000 in
private theorem adjacentNormalizedSlice_local [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : j.val = i.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀)
    (hQ : Q.IsAdjacentSliceNormalization P₀ L e)
    {s₀ : Fin B.length → ℂ}
    (hs₀ : normalizingNumerator T (Equiv.swap i j) L s₀ * P₀.denAt s₀ ≠ 0) :
    ∀ᶠ s in 𝓝 s₀,
      ∃ A : InducedMap T B π s (permutedBlocks (Equiv.swap i j) π)
          (permutedParameter (Equiv.swap i j) s),
        ∀ f, compactRestriction (A f) =
          Q.chartNumerator (parameterPoint T (adjacentDifference i j s)) (compactRestriction f) := by
  let := T.topology
  let d := adjacentRegularNormalizingNumerator T i j (L i j) * P₀.den
  have hd (s : Fin B.length → ℂ) :
      regularEval T d s = normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s := by
    change regularEval T (adjacentRegularNormalizingNumerator T i j (L i j)) s * P₀.denAt s = _
    rw [regularEval_adjacentRegularNormalizingNumerator hij]
  filter_upwards [eventually_regular_nonzero d (by rwa [hd])] with s hs
  rw [hd] at hs
  let n := normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s
  let m := Q.denAt (adjacentDifference i j s) * normalizingDenominator T (Equiv.swap i j) L e s
  refine ⟨(n⁻¹ * m) • P₀.num s, fun f => ?_⟩
  rw [Representation.IntertwiningMap.smul_apply, map_smul, P₀.chart]
  have h := adjacentNormalizedSlice_chart Q P₀ hBorel hij hP hQ f s
  rw [mul_smul, ← h, inv_smul_smul₀ hs]

set_option maxHeartbeats 800000 in
/-- Extend a slice satisfying the cleared normalization identity to a full rational
family while retaining the slice denominator at the active difference. -/
def adjacentNormalizedSlicePullback [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : j.val = i.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀)
    (hL : L i j ≠ 0) (hQ : Q.IsAdjacentSliceNormalization P₀ L e) :
    RationalFamily π (permutedBlocks (Equiv.swap i j) π) id (permutedParameter (Equiv.swap i j)) :=
  Q.adjacentSlicePullback (index_ne hij)
    (adjacentNormalizedSlice_local Q P₀ hBorel hij hP hQ
      (P₀.exists_adjacent_normalizing_nonzero hij hP hL).choose_spec)

theorem adjacentNormalizedSlicePullback_denAt [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : j.val = i.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀)
    (hL : L i j ≠ 0) (hQ : Q.IsAdjacentSliceNormalization P₀ L e) (s : Fin B.length → ℂ) :
    (Q.adjacentNormalizedSlicePullback P₀ hBorel hij hP hL hQ).denAt s =
      Q.denAt (adjacentDifference i j s) :=
  Q.adjacentSlicePullback_denAt (index_ne hij) _ s

set_option maxHeartbeats 800000 in
/-- The full family recovered from a normalized slice satisfies the everywhere-cleared
normalization identity. -/
theorem adjacentNormalizedSlicePullback_cleared [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (hij : j.val = i.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀)
    (hL : L i j ≠ 0) (hQ : Q.IsAdjacentSliceNormalization P₀ L e) (s : Fin B.length → ℂ) :
    let P := Q.adjacentNormalizedSlicePullback P₀ hBorel hij hP hL hQ
    (normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s) • P.num s =
      (P.denAt s * normalizingDenominator T (Equiv.swap i j) L e s) • P₀.num s := by
  let := T.topology
  dsimp only
  ext f
  apply compactRestriction_injective (permutedParameter (Equiv.swap i j) s)
  change compactRestriction (((normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s) •
    (Q.adjacentNormalizedSlicePullback P₀ hBorel hij hP hL hQ).num s) f) =
    compactRestriction ((((Q.adjacentNormalizedSlicePullback P₀ hBorel hij hP hL hQ).denAt s *
      normalizingDenominator T (Equiv.swap i j) L e s) • P₀.num s) f)
  simp only [Representation.IntertwiningMap.smul_apply, map_smul, chart,
    adjacentNormalizedSlicePullback, adjacentSlicePullback_denAt, adjacentSlicePullback_chartNumerator]
  exact adjacentNormalizedSlice_chart Q P₀ hBorel hij hP hQ f s

end RationalFamily

end Langlands.NormalizedIntertwining
