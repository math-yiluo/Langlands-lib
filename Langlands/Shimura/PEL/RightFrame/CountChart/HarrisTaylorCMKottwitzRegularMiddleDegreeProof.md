# Regular middle degree, CM pullback and spectral compatibility

`cmHarrisKottwitzRegularMiddleDegree` applies
`cmHarrisKottwitzRegularMiddleDegree_of_trace` to the
[virtual identity](HarrisTaylorCMKottwitzTraceIdentityProof.md) at the same
small level and universes. Under [the regular hypotheses](HarrisTaylorCMKottwitzRegularStatement.md),
`cmHarrisKottwitzRegularVanishing` and the fixed-vector comparisons leave
only degree `n−1` in (5.6) of Kottwitz, *Invent. Math.* **108** (1992), p. 663.
The positive degree of the auxiliary polynomial detects occurrence. At the
chart primes, nonzero signed multiplicity `a` yields spherical irreducibility.
Assuming also continuity of level cohomology in degree `n−1` and finiteness
of the corresponding level Hecke Hom, the theorem gives the Euler
polynomial of the actual continuous degree `n−1` multiplicity representation
at `vθ`, namely the reverse of the scalar extension of `P^{|a|}` with the
frame polynomial at `θ.comp (starRingEnd ℂ)`.

`cmHarrisKottwitzOutputPlace` then applies
`cmHarrisKottwitzOutputPlace_of_regularMiddleDegree`. For `w = vη` it uses
`θ = η.comp (starRingEnd ℂ)` on the original representation, giving the
formula at `w` on its CM pullback and the polynomial indexed by `η`.
The place calculation is `finitePlaceEquiv_harrisPlace_conjugatedBase`
and the Euler transport is `hasEulerPolynomialAt_pullback_cmConjugation`.
This transport preserves the order of the factors in the split rank-three
test. For multiplicities `(2,1)` the determinant valuations in fixed order
`(w,wbar)` remain `(1,2)`.

`cmHarrisKottwitzClozelOutput` applies `cmHarrisKottwitzClozelOutput_of_outputPlace`
in rank `r+1`. With compact adele quotient and a transfer satisfying
`RightFrame.IsClozelSimilitudeTransfer`, the polynomial furnished by the
transfer has the stated spectral roots at `w` and gives the Euler formula
when `a ≠ 0`. The [output comparison](HarrisTaylorCMKottwitzOutputPlace.md)
details the coefficient place, fixed-vector, continuity, finiteness and
exceptional set conditions for these two corollaries.
