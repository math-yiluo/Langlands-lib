# Euler polynomial at the requested place

The two implications in this module are internal consequences of the
[regular middle-degree statement](HarrisTaylorCMKottwitzRegularStatement.md),
the [CM place comparisons](../HarrisCohomologicalTransferLocalComparisons.md)
and the [Clozel transfer predicate](../HarrisClozelSimilitudeTransferStatement.md).
The normalization is that of [Frobenius places and right-frame tests](../../../../../notes/harris/cm-frame-frobenius-conventions.md).

## Transport of the original representation

`CMHarrisKottwitzOutputPlaceStatement` has the tower data, small level `U`,
coefficient and derived-category parameters of
`CMHarrisKottwitzRegularMiddleDegreeStatement`. Assume the division and rank
conditions, absolute irreducibility and regular highest weight for the
algebraic coefficient, and admissibility and absolute irreducibility for the
ordinary finite adelic component. The conclusions on vanishing off the middle
degree, occurrence, the signed integer `a`, the exceptional rational primes
and sphericity for nonzero multiplicity are unchanged.

Take `a ≠ 0`, an unramified prime outside that set, an unramified chart with
the prescribed ordinary level splitting and a compatible factorization of the
ordinary representation. Write `w = vη` for the place given by `η` and the
distinguished CM embedding. Take a frame polynomial `P` at `η`, any allowed
square root and a coefficient place `λ` away from that prime. With fixed-vector
comparisons in all degrees, continuity of level cohomology and finiteness of
the level Hecke Hom in degree `n−1`, write `M` for the actual continuous
`cmHarrisLambdaHeckeMultiplicityObjects` in degree `n−1` over `K_λ`. Then the
Euler polynomial at `w` of the pullback of `M` by CM conjugation is

\[
  \operatorname{reverse}\big((P^{|a|})_{K_\lambda}\big).
\]

`cmHarrisKottwitzOutputPlace_of_regularMiddleDegree` carries the witnesses
through unchanged. It applies `hasEulerPolynomialAt_pullback_cmConjugation`
and rewrites the place by `finitePlaceEquiv_harrisPlace_conjugatedBase`.
This leaves the original `M` at `vθ` with `θ = η.comp (starRingEnd ℂ)`.
By `star_star`, `θ.comp (starRingEnd ℂ) = η`, exactly the polynomial index
needed in the regular formula. For example, the split rank-three test with
multiplicities `(2,1)` has transported determinant valuations `(1,2)` in the
fixed order `(w,w̄)`. Pullback changes the representation evaluated at `w`.
It introduces no further switch of the spectral parameters.

## Combining the two local formulas

`CMHarrisKottwitzClozelOutputStatement` takes `n = r+1`, compactness of the
adele quotient of `F`, and the same tower and division and rank assumptions.
Assume `RightFrame.IsClozelSimilitudeTransfer D C c j πf ρ U` for the given
cuspidal class and `j : K → ℂ`. The conclusion supplies `a`, a finite set of
rational primes, an algebraic Hecke character `μ` and a spectral system `s`
for `c`, with the same vanishing and occurrence assertions. In the preceding
local setting also require `w ∉ s.exceptional`. The component is spherical
irreducible and there are a square root and a frame polynomial `P` at `η`
whose roots through `j`, with multiplicities, are

\[
  q_w^{r/2}\,\mu_w(\varpi)\,t,\qquad t\in s_w,
\]

for every uniformizer `ϖ` at `w`. For `a ≠ 0` this **same** `P` gives the
Euler formula above under the same coefficient and comparison assumptions.

`cmHarrisKottwitzClozelOutput_of_outputPlace` extracts the regularity and
representation hypotheses from the transfer predicate. It unions the two
finite sets of rational primes, uses the transfer's existence and root clauses
at `η`, and applies the output-place statement to the resulting polynomial.
The calculus of conjugation is confined to the first implication. These
implications neither construct a transfer nor assert occurrence for every
transfer.
