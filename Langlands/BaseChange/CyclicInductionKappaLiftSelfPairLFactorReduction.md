# Reduction: the self-pair L-factor of a `κ`-lift of a discrete series

The module `Langlands.BaseChange.CyclicInductionKappaLiftSelfPairLFactorReduction` defines the
proposition `CyclicInductionKappaLiftSelfPairLFactorReductionStatement.{u, v, uV, uW}` and proves
it as `cyclicInductionKappaLiftSelfPairLFactor_of_inputs`. The proposition states that
`CyclicInductionKappaLiftSelfPairLFactorStatement.{u, v, uV, uW}` (Henniart–Herb 1995, 5.1,
Theorem (b), with `τ' = τ̌`: `L(s, π × π̌) = ∏_{k < d} L(s, τ × (τ ∘ σ₀^k)ˇ)`) follows from two
statements:

1. `CyclicInductionDiscreteSeriesPairLFactorStatement.{u, v, uV, uW, uV, uW}` (Henniart–Herb
   8.1, Theorem (B), module `Langlands.BaseChange.CyclicInductionDiscreteSeriesPairLFactorStatement`):
   for irreducible admissible `κ`-lifts `π`, `π'` of irreducible square-integrable `τ`, `τ'`,
   `L(s, π × π') = ∏_{k < d} L(s, τ × (τ' ∘ σ₀^k))`, in the form `P = ∏_k Q_k(X^f)` with
   `q_E = q_F^f`;
2. `CyclicInductionKappaLiftContragredientStatement.{u, v, uV, uW}` (Henniart–Herb 4.5,
   Proposition (c), module `Langlands.BaseChange.CyclicInductionKappaLiftContragredientStatement`):
   if `π` is an irreducible admissible `κ`-lift of an irreducible admissible `τ`, then `π̌` is a
   `κ`-lift of `τ̌`.

This module does not prove either of them. The first is used with both pairs of universe
parameters equal to `uV, uW`, because `π̌` acts on `SmoothDual π : Type uV` and `τ̌` on
`SmoothDual τ : Type uW`.

## Helper theorem

`isSquareIntegrable_smoothContragredient`: over a nonarchimedean local field `K` given by
instances, if `ρ` is a representation of `GL_n(K)` with `JacquetLanglands.IsSquareIntegrable ρ`,
then `JacquetLanglands.IsSquareIntegrable (smoothContragredient ρ)`. For each Haar measure `μ` on
the central quotient, `μ` is invariant under inversion (`centralQuotient_isInvInvariant`, module
`Langlands.BaseChange.CentralQuotientFormalDegree`); square-integrability modulo the centre is
square-integrability modulo the central subgroup `Subgroup.center`
(`isSquareIntegrableModCentralSubgroup_center_iff`, module
`Langlands.BaseChange.PadicSquareIntegrableNotInduced`), which passes to the smooth
contragredient (`HarishChandraSchwartz.IsSquareIntegrableModCentralSubgroup.smoothContragredient`,
module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SquareIntegrableSemisimplicity`), since
every open subgroup of `GL_n(K)` contains a compact open subgroup
(`LevelZero.compactOpen_cofinal`, module `Langlands.Representation.LevelZero.Existence`). The
module `Langlands.BaseChange.PadicSquareIntegrableNotInduced` proves the same fact as
`PadicField.TopologicalData.isSquareIntegrable_smoothContragredient` for `p`-adic fields given by
topological data; the theorem here is for the predicate `JacquetLanglands.IsSquareIntegrable` over
a field given by instances.

## Proof of the reduction

Let `π` be an irreducible admissible `κ`-lift of the irreducible square-integrable `τ`, with
intertwiner `A` and constant `c`.

1. Statement 2 gives admissibility of `τ̌` and `π̌`, an intertwiner `A'` and a constant `c'`
   with `IsKappaLift b κ σ₀ e₀ τ̌ _ π̌ _ A' c'`.
2. `τ̌` and `π̌` are irreducible (`CompactSplitting.isIrreducible_smoothContragredient`, module
   `Langlands.Representation.CompactCoefficient.AdmissibleRetraction`, with
   `LevelZero.compactOpen_cofinal`), and `τ̌` is square-integrable by the helper theorem.
3. Statement 1 for `m' = m`, `e₀' = e₀`, `τ' = τ̌`, `π' = π̌` gives `ψF`, `νF`, `ψE`, `νE`,
   `f`, `P` and `Q` with `q_E = q_F^f`, `IsPadicRankLPolynomial ψF νF π π̌ P`,
   `IsPadicRankLPolynomial ψE νE τ (τ̌ ∘ σ₀^k) (Q k)` for `k < d`, and
   `P = ∏_{k < d} (Q k).comp (X ^ f)`.
4. For each `k`, the representations `τ̌ ∘ σ₀^k` and `(τ ∘ σ₀^k)ˇ` are isomorphic: the smooth
   dual of `τ ∘ σ₀^k` is the smooth dual of `τ`, because `σ₀^k` acts on `GL_m(E)` by an
   automorphism of topological groups (`smoothContragredientCompEquiv`, module
   `Langlands.BaseChange.DegreeOneSigmaSelfPairEuler`, applied to `entrywiseAutContinuous`,
   module `Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers`). L-polynomials are
   invariant under isomorphisms of either factor
   (`AllField.RankinSelberg.IsPadicRankLPolynomial.congr_equiv`), so
   `IsPadicRankLPolynomial ψE νE τ (τ ∘ σ₀^k)ˇ (Q k)`, which is the conclusion of the target
   with the same `ψF`, `νF`, `ψE`, `νE`, `f`, `P`, `Q`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e` (PDF page = printed
page − 130). Henniart–Herb state Theorem 5.1 (printed pp. 150–151) as an immediate consequence
of Theorem 8.1 (printed p. 173) and Proposition 4.5(b) (printed p. 149), the twist by a
character of `F`, which passes from square-integrable to essentially square-integrable
representations. For square-integrable `τ` that twist is not needed, and `τ' = τ̌` is covered by
Theorem 8.1(B) once `π̌` is known to lift `τ̌` (Proposition 4.5(c)).
[DOI](https://doi.org/10.1215/S0012-7094-95-07807-7)
