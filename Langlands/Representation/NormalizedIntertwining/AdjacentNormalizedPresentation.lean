import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizingFactor
import Langlands.Representation.NormalizedIntertwining.AdjacentParameter
import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Plancherel.UnramifiedStableLimit
import Langlands.Representation.RankinSelberg.LanglandsLFactor

/-! # A rational presentation for an adjacent normalized operator -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel Plancherel.UnramifiedOperatorFamily
open scoped Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

variable (T : F.TopologicalData)

/-- Evaluation at the uniformizer to an integer power on the one-coordinate character torus. -/
def sliceSpectralPower (k : ℤ) : RegularFunction T Unit :=
  letI := T.topology
  unramifiedEvaluationRegular (parameterNorms T Unit) (fun _ => T.uniformizerUnit ^ k)

@[simp]
theorem regularEval_sliceSpectralPower (k : ℤ) (z : Unit → ℂ) :
    regularEval T (sliceSpectralPower T k) z =
      RankinSelberg.spectralPoint T.residueCardinality (z ()) ^ k := by
  let := T.topology
  change ((parameterPoint T z).val (fun _ => T.uniformizerUnit ^ k) : ℂ) = _
  change ((∏ x : Unit, T.unramifiedCharacter
    (LocalFactor.spectralParameter T.residueCardinality T.residueCardinality_real_pos (z x))
    (T.uniformizerUnit ^ k)) : ℂ) = _
  rw [Fintype.prod_unique, map_zpow, T.unramifiedCharacter_uniformizer, Units.val_zpow_eq_zpow_val,
    RankinSelberg.spectralPoint_eq_spectralParameter _ T.residueCardinality_real_pos]

/-- The shifted L-polynomial of one exchanged pair as a regular function of its ratio. -/
def sliceNormalizingNumerator (P : ℂ[X]) : RegularFunction T Unit :=
  Polynomial.aeval
    (algebraMap ℂ _ (RankinSelberg.spectralPoint T.residueCardinality 1) *
      sliceSpectralPower T 1) P

/-- The unshifted L-polynomial times the epsilon monomial as a regular function of the ratio. -/
def sliceNormalizingDenominator (P : ℂ[X]) (e : ℂˣ × ℤ) : RegularFunction T Unit :=
  Polynomial.aeval (sliceSpectralPower T 1) P *
    (algebraMap ℂ _ (e.1 : ℂ) * sliceSpectralPower T e.2)

@[simp]
theorem regularEval_sliceNormalizingNumerator (P : ℂ[X]) (z : Unit → ℂ) :
    regularEval T (sliceNormalizingNumerator T P) z =
      pairNormalizingNumerator T.residueCardinality P
        (RankinSelberg.spectralPoint T.residueCardinality (z ())) := by
  let := T.topology
  change UnramifiedOperatorFamily.regularEval (parameterPoint T z)
    (sliceNormalizingNumerator T P) = _
  rw [sliceNormalizingNumerator, ← Polynomial.aeval_algHom_apply, map_mul, AlgHom.commutes]
  change Polynomial.aeval (_ * regularEval T (sliceSpectralPower T 1) z) P = _
  rw [regularEval_sliceSpectralPower, zpow_one]
  rfl

@[simp]
theorem regularEval_sliceNormalizingDenominator (P : ℂ[X]) (e : ℂˣ × ℤ) (z : Unit → ℂ) :
    regularEval T (sliceNormalizingDenominator T P e) z =
      pairNormalizingDenominator P e (RankinSelberg.spectralPoint T.residueCardinality (z ())) := by
  let := T.topology
  change UnramifiedOperatorFamily.regularEval (parameterPoint T z)
    (sliceNormalizingDenominator T P e) = _
  rw [sliceNormalizingDenominator, map_mul, map_mul, ← Polynomial.aeval_algHom_apply,
    AlgHom.commutes]
  change Polynomial.aeval (regularEval T (sliceSpectralPower T 1) z) P *
    ((e.1 : ℂ) * regularEval T (sliceSpectralPower T e.2) z) = _
  rw [regularEval_sliceSpectralPower, regularEval_sliceSpectralPower, zpow_one]
  rfl

variable {T} {m : ℕ} {i j : Fin m}

private theorem adjacent_index_ne (hij : j.val = i.val + 1) : i ≠ j := by
  intro h
  subst j
  omega

/-- A regular realization of the numerator of the normalizing factor for an adjacent exchange. -/
def adjacentRegularNormalizingNumerator (T : F.TopologicalData)
    (i j : Fin m) (P : ℂ[X]) : RegularFunction T (Fin m) :=
  pullbackRegularParameter (adjacentDifferenceCoordinates T i j)
    (adjacentDifferenceCoordinates_kernel T i j) (sliceNormalizingNumerator T P)

/-- A regular realization of the denominator of the normalizing factor for an adjacent exchange. -/
def adjacentRegularNormalizingDenominator (T : F.TopologicalData)
    (i j : Fin m) (P : ℂ[X]) (e : ℂˣ × ℤ) : RegularFunction T (Fin m) :=
  pullbackRegularParameter (adjacentDifferenceCoordinates T i j)
    (adjacentDifferenceCoordinates_kernel T i j) (sliceNormalizingDenominator T P e)

theorem regularEval_adjacentRegularNormalizingNumerator (hij : j.val = i.val + 1)
    (L : Fin m → Fin m → ℂ[X]) (s : Fin m → ℂ) :
    regularEval T (adjacentRegularNormalizingNumerator T i j (L i j)) s =
      normalizingNumerator T (Equiv.swap i j) L s := by
  rw [normalizingNumerator_adjacentSwap T hij.symm]
  simp only [adjacentRegularNormalizingNumerator, regularEval, pullbackRegularParameter_apply,
    pullbackParameterCharacter_adjacentDifference T (adjacent_index_ne hij)]
  exact regularEval_sliceNormalizingNumerator T (L i j) (adjacentDifference i j s)

theorem regularEval_adjacentRegularNormalizingDenominator (hij : j.val = i.val + 1)
    (L : Fin m → Fin m → ℂ[X]) (e : Fin m → Fin m → ℂˣ × ℤ) (s : Fin m → ℂ) :
    regularEval T (adjacentRegularNormalizingDenominator T i j (L i j) (e i j)) s =
      normalizingDenominator T (Equiv.swap i j) L e s := by
  rw [normalizingDenominator_adjacentSwap T hij.symm]
  simp only [adjacentRegularNormalizingDenominator, regularEval, pullbackRegularParameter_apply,
    pullbackParameterCharacter_adjacentDifference T (adjacent_index_ne hij)]
  exact regularEval_sliceNormalizingDenominator T (L i j) (e i j) (adjacentDifference i j s)

variable {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {a b : Fin B.length}

namespace RationalFamily

variable (P₀ : RationalFamily π (permutedBlocks (Equiv.swap a b) π) id
  (permutedParameter (Equiv.swap a b)))

set_option maxHeartbeats 600000 in
/-- The numerator of the normalizing factor and the unnormalized denominator have a common
nonzero point on the adjacent slice, within the convergence half-space. -/
theorem exists_adjacent_normalizing_nonzero [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hab : b.val = a.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap a b) π P₀)
    {L : Fin B.length → Fin B.length → ℂ[X]} (hL : L a b ≠ 0) :
    ∃ z, normalizingNumerator T (Equiv.swap a b) L (adjacentSlice a z) *
      P₀.denAt (adjacentSlice a z) ≠ 0 := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨_, ⟨x, hx, rfl⟩, hroot⟩ :=
    ((RankinSelberg.infinite_spectralPoints_on_right T.residueCardinality_gt_one (1 + c)).sdiff
      (Polynomial.finite_setOfPred_isRoot hL)).nonempty
  let z : Unit → ℂ := fun _ => ((x - 1 : ℝ) : ℂ)
  let s := adjacentSlice a z
  have hdiff : s a - s b = z () :=
    congrFun (adjacentDifference_slice (adjacent_index_ne hab) z) ()
  have hs : c < (s a - s b).re := by
    rw [hdiff]
    change c < x - 1
    change 1 + c < x at hx
    linarith
  have hshift : (s a - s b) + 1 = (x : ℂ) := by
    rw [hdiff]
    dsimp only [z]
    push_cast
    ring
  refine ⟨z, mul_ne_zero ?_ ?_⟩
  · rw [normalizingNumerator_adjacentSwap T hab.symm, pairNormalizingNumerator,
      ← RankinSelberg.spectralPoint_add T.residueCardinality_gt_one, hshift]
    exact hroot
  · exact (hc s (by
      rw [permutationInversions_adjacentSwap hab.symm]
      intro ij hij
      obtain rfl := Finset.mem_singleton.mp hij
      exact hs)).1

set_option maxHeartbeats 600000 in
/-- Rescale an unnormalized adjacent presentation by the inverse of the normalizing factor.
The new denominator multiplies the old denominator by the shifted L-polynomial, and the
new compact and actual numerators multiply the old numerators by the unshifted polynomial
times the epsilon monomial. -/
def adjacentNormalization [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hab : b.val = a.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap a b) π P₀)
    {L : Fin B.length → Fin B.length → ℂ[X]} (hL : L a b ≠ 0)
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ) :
    RationalFamily π (permutedBlocks (Equiv.swap a b) π) id (permutedParameter (Equiv.swap a b)) where
  den := adjacentRegularNormalizingNumerator T a b (L a b) * P₀.den
  den_ne_zero := by
    obtain ⟨z, hz⟩ := P₀.exists_adjacent_normalizing_nonzero hab hP hL
    refine ⟨adjacentSlice a z, ?_⟩
    let := T.topology
    change UnramifiedOperatorFamily.regularEval (parameterPoint T (adjacentSlice a z))
      (adjacentRegularNormalizingNumerator T a b (L a b) * P₀.den) ≠ 0
    rw [map_mul, UnramifiedOperatorFamily.regularEval_apply,
      UnramifiedOperatorFamily.regularEval_apply]
    change regularEval T (adjacentRegularNormalizingNumerator T a b (L a b)) _
      * P₀.denAt _ ≠ 0
    rwa [regularEval_adjacentRegularNormalizingNumerator hab]
  chartNumerator χ :=
    (adjacentRegularNormalizingDenominator T a b (L a b) (e a b)).val χ • P₀.chartNumerator χ
  chartNumerator_polynomial := by
    let := T.topology
    exact P₀.chartNumerator_polynomial.regular_smul _
  num s := normalizingDenominator T (Equiv.swap a b) L e s • P₀.num s
  chart s f := by
    let := T.topology
    rw [Representation.IntertwiningMap.smul_apply, map_smul, LinearMap.smul_apply, P₀.chart]
    congr 1
    exact (regularEval_adjacentRegularNormalizingDenominator hab L e s).symm

theorem adjacentNormalization_denAt [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    (hab : b.val = a.val + 1) (hP : IsUnnormalizedPresentation μ (Equiv.swap a b) π P₀)
    {L : Fin B.length → Fin B.length → ℂ[X]} (hL : L a b ≠ 0)
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ) (s : Fin B.length → ℂ) :
    (P₀.adjacentNormalization hab hP hL e).denAt s =
      normalizingNumerator T (Equiv.swap a b) L s * P₀.denAt s := by
  let := T.topology
  change UnramifiedOperatorFamily.regularEval (parameterPoint T s)
    (adjacentRegularNormalizingNumerator T a b (L a b) * P₀.den) = _
  rw [map_mul]
  exact congrArg (· * P₀.denAt s) (regularEval_adjacentRegularNormalizingNumerator hab L s)

end RationalFamily

variable (F)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

private theorem blockPairLPolynomial_ne_zero {n t : ℕ}
    {ρ : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {ρ' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {P : ℂ[X]} (h : IsBlockPairLPolynomial F ψ ν ρ ρ' P) : P ≠ 0 := by
  cases n <;> cases t
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact RankinSelberg.IsLanglandsPairLPolynomial.ne_zero h

/-- Certified adjacent normalization factors and an unnormalized rational presentation yield
a normalized rational presentation that is regular at some point of the active slice. -/
theorem exists_normalizedPresentation_adjacentSwap
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hab : b.val = a.val + 1)
    {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hLe : IsInversionPairFactors F ψ ν (Equiv.swap a b) π L e)
    {P₀ : RationalFamily π (permutedBlocks (Equiv.swap a b) π) id
      (permutedParameter (Equiv.swap a b))}
    (hP : IsSelfDualUnnormalizedPresentation F ψ ν (Equiv.swap a b) π P₀) :
    ∃ P, IsNormalizedPresentation F ψ ν (Equiv.swap a b) π P ∧
      ∃ z, P.IsRegularAt (adjacentSlice a z) := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  have hL := blockPairLPolynomial_ne_zero F ψ ν
    ((hLe (a, b) (by rw [permutationInversions_adjacentSwap hab.symm]; simp)).1)
  let P := P₀.adjacentNormalization hab hP hL e
  refine ⟨P, ⟨L, e, P₀, hLe, hP, fun s => ?_⟩, ?_⟩
  · rw [show P.denAt s = _ from P₀.adjacentNormalization_denAt hab hP hL e s]
    change _ • (normalizingDenominator _ _ _ _ s • P₀.num s) = _
    rw [smul_smul]
  · obtain ⟨z, hz⟩ := P₀.exists_adjacent_normalizing_nonzero hab hP hL
    refine ⟨z, ?_⟩
    change P.denAt (adjacentSlice a z) ≠ 0
    rwa [P₀.adjacentNormalization_denAt hab hP hL e (adjacentSlice a z)]

end Langlands.NormalizedIntertwining
