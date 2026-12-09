# Uniqueness of orbit measures at regular points

Module `Langlands.Representation.RealReductive.UnitaryCartan.OrbitMeasureUniqueness`.

Let `ι` be a finite index type and `G = productUnitaryGroup ι n p`, the unitary group of the
signature adjoint `σ` on `A = ProductMatrices ι n = ι → M_n(ℂ)` (module
`Langlands.Representation.RealReductive.UnitaryCartan`). For `δ ∈ G` the structure
`OrbitMeasures ι n p μG δ c` of that module consists of a Haar measure on the centralizer
`pointCentralizer ι n p δ` whose density with respect to the trace form
`B(X, Y) = ∑_i Re tr(X_i Y_i)` on the centralizer Lie algebra is `c`, together with a measure on
the coset space `H \ G` (`LeftQuotient H`, cosets `Hg`) compatible with `μG` and that Haar
measure. The orbital integral `orbitalIntegral δ ν f` is `∫_{H \ G} f(x⁻¹ δ x) dν`. A
`StableClassMeasures ι n p μG u c` is a complete, irredundant family of representatives of the
`G`-conjugacy classes in the stable class of `u`, each with orbit measures of density `c`; its
`stableOrbitalIntegral f` is the sum of their orbital integrals.

This module shows that at a regular point (a point whose factors have `n` distinct eigenvalues,
`IsRegularPoint`) none of these integrals depends on the choices made.

## Main results

- `isSemisimple_toLin'_of_isRegularPoint`: each factor `δ_i` of a regular point is a semisimple
  endomorphism of `ℂⁿ`.
- `centralizerLie_trace_nondegenerate_of_isRegularPoint`: for regular `δ`, the trace form `B` is
  nondegenerate on the Lie algebra `centralizerLie ι n p δ` of the centralizer of `δ`.
- `OrbitMeasures.centralizer_eq_of_isRegularPoint`: for regular `δ`, `0 < c`, and two orbit
  measures `M, M'` of density `c` at `δ`, the centralizer Haar measures agree.
- `OrbitMeasures.quotient_eq_of_isRegularPoint`: under the same hypotheses the measures on
  `H \ G` agree.
- `OrbitMeasures.orbitalIntegral_eq_of_isRegularPoint`: hence
  `orbitalIntegral δ M.quotient f = orbitalIntegral δ M'.quotient f` for every `f : G → ℂ`.
- `StableClassMeasures.stableOrbitalIntegral_eq_of_isRegularPoint`: for a left-invariant measure
  `μG`, a regular `u`, `0 < c` and two families `S, S'` of stable class measures at `u`,
  `S.stableOrbitalIntegral f = S'.stableOrbitalIntegral f`.

## Proof

Semisimplicity: the regular point is diagonalized by the frame of `exists_frame` (module
`UnitaryCartan.RegularSlices`), `δ_i = P_i diag(l_i) P_i⁻¹`, and a diagonal matrix is semisimple
(`Langlands.BaseChange.isSemisimple_toLin'_diagonal`, transported by
`isSemisimple_toLin'_conj_iff`).

Nondegeneracy: the centralizer Lie algebra of `δ` is the skew commutant
`{X | σ X = -X, X δ = δ X}`, and the Library theorem
`productMatrixTraceForm_nondegenerate_skewCommutant` gives nondegeneracy of the trace form on the
skew commutant of a `σ`-unitary point with semisimple factors.

Centralizer measures: two Haar measures on the centralizer with the same positive density with
respect to a nondegenerate form are equal (`eq_of_unitaryHasTraceDensity`, module
`UnitaryCompactCentralizer`); the centralizer is second countable as a subspace of `A`.

Quotient measures: with the same Haar measure on the closed subgroup `H`, two measures on
`H \ G` compatible with `μG` are equal (`IsCompatible.unique`). The orbital integrals then agree
by rewriting.

Stable orbital integrals: each representative of `S` is `G`-conjugate to exactly one
representative of `S'` (exhaustiveness of `S'`), which defines a bijection `π` of the index sets
(injective and surjective by the irredundancy of `S` and `S'`). For each index `k`,
`OrbitMeasures.exists_conj` (module `UnitaryCartan.MeasureTransport`) moves the orbit measures of
the `k`-th representative of `S` to orbit measures of density `c` at the conjugate
representative `π k` of `S'`, with the same orbital integral; that representative is regular,
being stably conjugate to `u`, so its orbital integral does not depend on the orbit measures.
Reindexing the finite sum by `π` gives the equality.
