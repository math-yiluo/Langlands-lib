# From power traces to the characteristic rational function

`CMHarrisKottwitzTraceIdentityReductionStatement` is the implication from
`CountChart.CMHarrisKottwitzPowerTraceIdentityStatement` to
`CountChart.CMHarrisKottwitzTraceIdentityStatement`. It expresses the step
from (5.5) to (5.6) in Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. **108** (1992), §5,
pp. 661–664, especially p. 663. Both sides use the same division and rank
hypotheses, absolutely irreducible algebraic coefficient and admissible
absolutely irreducible finite representation, CM tower data and small level,
with both derived-category universes as in the
[virtual and regular statements](HarrisTaylorCMKottwitzRegularStatement.md).
Regularity enters only in the middle-degree consequence.

## Proof of the implication

`cmHarrisKottwitzTraceIdentity_of_powerTrace` uses the following steps.

1. Keep the signed integer `a` and enlarge the exceptional set `S` of the
   power traces by the rational primes corresponding to the finite set `S₀`
   in `cmHarrisKottwitzGoodReductionUnramified`. This supplies unramifiedness
   for all needed degrees and coefficient places at once.
2. In the auxiliary clause take `S₀` as the set to avoid. For every `λ` this
   gives a place away from its residue characteristic and a monic polynomial
   of positive degree with nonzero constant term. Apply
   `cmHarrisKottwitz_traceIdentity_atPlace`. In degrees above `2(n−1)` use
   `cmHarrisKottwitzCohomologyDegreeBound` and
   `subsingleton_cmHarrisHeckeMultiplicity_of_level` under the fixed-vector
   comparison.
3. At a chart prime verify avoidance of `S` and `S₀` and pass through the
   implication from `a ≠ 0` to spherical irreducibility. For a frame polynomial
   at `θ.comp (starRingEnd ℂ)`, use `monic_and_natDegree` and `eval_zero_ne_zero`
   to apply the same at-place lemma at `vθ`. No division by `a` occurs. For a
   nonspherical component use its separate power-trace clause with `P = 1`,
   also at `vθ`.

The [at-place lemma](../../HarrisTaylorCMKottwitzTraceIdentityInputs.md) uses
`complexPowerTrace_eq_rootPowerSum` for the automorphisms in the trace data
and `alternatingPolynomial_eq_zpow_of_eventual_powerSums`. Eventual powers
suffice because none of the characteristic polynomials or the comparison
polynomial vanishes at zero. With the fixed-vector comparison the intertwining
equivalences identify these characteristic polynomials with those of geometric
Frobenius on the actual multiplicity spaces.

## Middle degree and output

`cmHarrisKottwitzRegularMiddleDegree_of_trace` applies
`cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity` to the virtual identity
and `cmHarrisKottwitzRegularVanishing`. This isolates degree `n−1` for regular
highest weight, yielding the occurrence equivalence and, for `a ≠ 0`, the
Euler polynomial obtained by reversing the scalar extension of `P^{|a|}`.
No weight bound enters either step.

For the subsequent change of place see
[the CM pullback and spectral comparison](HarrisTaylorCMKottwitzOutputPlace.md).
`cmHarrisKottwitzOutputPlace_of_regularMiddleDegree` takes `θ = η ∘ conj` so
that `P` uses `η`. The same `P` at `vη` then works with the transfer predicate
by `cmHarrisKottwitzClozelOutput_of_outputPlace`. In particular the change of
place leaves the transported rank-three determinant valuations `(1,2)` for
multiplicities `(2,1)` in fixed factor order.
