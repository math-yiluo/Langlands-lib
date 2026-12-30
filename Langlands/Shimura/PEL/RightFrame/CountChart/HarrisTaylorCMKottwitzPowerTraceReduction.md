# From unrestricted Hecke–Frobenius comparison to power traces

In `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart`,
`cmHarrisKottwitzPowerTraceReduction` proves
`CMHarrisKottwitzPowerTraceReductionStatement`. At a fixed small level and the
same geometric, coefficient and derived-category data, the premise is
[the unrestricted Hecke–Frobenius comparison](HarrisTaylorCMKottwitzHeckeFrobeniusTraceStatement.md)
and the conclusion is the last of the
[three power-trace statements](HarrisTaylorCMKottwitzPowerTraceStatements.md).
The intermediate theorems give the individual implications. This is an internal
derivation of the projection in Kottwitz (5.4)–(5.5) and of spherical support.
The unrestricted comparison remains a hypothesis throughout the composition.

## Projection

`cmHarrisKottwitzHeckeTrace_of_heckeFrobeniusTrace` fixes any admissible
absolutely irreducible `πf` with nonzero level invariants and **any** isolating
datum `s, c, S₁`, under the division, rank and absolute irreducibility hypotheses
of `CMHarrisKottwitzHeckeTraceStatement`. The comparison applies to this whole
Hecke combination `h`, giving a finite exception set `Sf`.
`RightFrame.cmHarrisKottwitzSpectralIsolation` gives a single signed integer
`a` and exception set `Sb`. Both are fixed before the choice of chart, local
factor, coefficient place and exponent. The chart assertion uses `Sf ∪ Sb`.

The level invariants in each degree are finite-dimensional by the finite
model in `cmHarrisTowerSemisimpleHeckeModel` and scalar extension via
`heckeModelExtendScalars`. Fix the level splitting and a tensor decomposition
of `πf` as in the chart assertion. `RightFrame.isAdmissible_localComponent`
gives local admissibility. Fix any frame polynomial `P` as in that assertion,
any allowed coefficient place `λ` and the embedding `j₀` of its completion
obtained from `coefficientCompletionEmbedding` and `padicAlgClComplexEquiv`.

For each \(k\ge1\), `KottwitzLocal.sphericalBaseChangeExistence` supplies a
test `T` and a base change `B` at \(\theta^c=\theta\circ\mathrm{conj}\). The
unrestricted comparison at **θ** takes precisely this `T` and `B`. On writing
\(A\) for the alternating trace on the level invariants and \(\chi\) for the
spherical Hecke trace of the local component, it and spectral isolation yield
\[
 n A(h_\lambda\circ\Phi_{v_\theta}^{k})
   = A(h_\lambda\circ B.\mathrm{fj})
   = n a\,\chi(B.\mathrm{fj})
\]
in \(K_\lambda\), with the scalar extension of \(\chi\) understood. Here `a`
comes from the Euler characteristic of the full tower via spectral isolation.
The factor from the number of copies of the canonical model stays in that
normalization. Only `n` is cancelled, using positive rank and characteristic
zero. In particular this cancellation works when `a = 0`.

`KottwitzLocal.sphericalTraceIdentity` applied to `B` and `hP` computes the
image of \(\chi(B.\mathrm{fj})\) as the \(k\)-th root power sum of the image
of `P` under \(j_0|_K\). The type of `B` pins the embedding to \(\theta^c\),
which is also the index of the normalized lift and operator in `hP`.
Applying \(j_0\) to the cancelled identity and distributing it over the sum
proves `CMHarrisKottwitzHeckeTraceAt` with threshold one. In the split
rank-three example of the statement page this uses determinant valuations
\((1,2)\) at the fixed factors \((w,\bar w)\), with geometric Frobenius still
at \(w=v_\theta\). Projection does not reindex the place.

## The auxiliary prime

`KottwitzUnramified.exists_goodPrimes_factorization` uses cofiniteness of the
good primes and commutativity of the unramified chart Hecke algebra to supply
another finite set `S₂`. Given `ℓ` and `T` in the auxiliary clause, choose a
prime larger than all elements of `Sf ∪ Sb ∪ S₂` and all primes of `insert ℓ T`.
`primesEquiv_rationalPrimePlace` verifies the exclusion in terms of places.
Obtain a chart and a tensor factorization there. Local sphericity follows
from `isSphericalIrreducible_of_fixedVectors_ne_bot`. Choose an embedding `θ`
and a square root of the residue prime. At \(\theta^c\),
`KottwitzLocal.framePolynomialExistence` supplies `P` over `K`, including the
descent from the algebraic closure. Monicity and nonvanishing at zero come
from the frame polynomial lemmas. The degree is a product of positive
binomial coefficients since each Hodge multiplicity and its conjugate sum
to `n`. Apply the chart calculation with this `P` at the place of `θ`.

## Fixed vectors and support

`cmHarrisKottwitzFixedVectorPowerTrace_of_heckeTrace` takes the isolating
combination and the projections in every degree from
`cmHarrisKottwitzIsolatingHeckeFunction`. It uses the projected formula at
that datum. `cmHarrisKottwitzAtPlaceTrace_of_heckeTraceAt` turns each trace
into the model assertion, retaining the degreewise condition on the
fixed-vector comparison, the same `a`, the same `P` and the same place.
This works both for the auxiliary prime with arbitrary avoidance and at
every chart.

`cmHarrisKottwitzPowerTraceIdentity_of_fixedVectorPowerTrace` splits on the
ordinary level invariants. When they are nonzero the preceding assertion gives
the two trace clauses. Every component at the specified split level is
spherical by `isSphericalIrreducible_of_fixedVectors_ne_bot`, proving support
and ruling out the non-spherical case. For zero fixed space use `a = 0` and
`S = ∅`. The lemma `cmHarrisKottwitzAtPlaceTrace_zero_of_fixedVectors_eq_bot`
works at every place with every polynomial, including `1` in the non-spherical
clause. Infinitely many rational primes give an auxiliary place outside
`insert ℓ T`, with any place above it and polynomial \(X-1\). This argument
uses the fixed space itself and requires no weight separation.

## Source and scope

R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §1 pp. 655–657 (isolating test, coefficient
field, signed multiplicity), §5 pp. 661–663 (projection and (5.1)–(5.5)),
§6 p. 664 (support conclusion). Literature ID
`kottwitz-1992-lambda-adic-simple-shimura`, SHA-256
`749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
The paired statement pages above give the moduli and frame conventions. The
calculation adapts the separation of the three steps in the `RightFrame`
modules `HarrisTaylorCMKottwitzHeckeTraceReduction`,
`HarrisTaylorCMKottwitzHeckeTraceInputs` and `HarrisTaylorCMKottwitzPowerTraceReduction`
to the count embedding. The only input comparing Frobenius with the local
Hecke action is the unrestricted `CountChart` premise.
