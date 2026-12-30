# Kottwitz's virtual identity and regular middle degree on the CM tower

`HarrisTaylorCMWeilLevel.RightFrame.CountChart` separates two embeddings.
Write `Φ` for the Harris CM section, `c` for complex conjugation and
`vθ = (harrisPlace p₀ θ (Φ C.distinguished)).1`. On the original CM tower
geometric Frobenius is at `vθ`. The polynomial for the ordinary finite adelic
representation is `IsKottwitzFramePolynomial` at `θc = θ.comp (starRingEnd ℂ)`.
The local component, Hodge function, square root and ordinary level
`inverseOpposite U.obj` are unchanged.

## Sources and normalization

Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. **108** (1992), pp. 654–658, sets up the Hecke action,
the multiplicity spaces and the Frobenius convention. Section 5, pp. 661–664,
passes from the fixed point trace to (5.5) and then (5.6) on p. 663. The latter
is the virtual polynomial identity below. The passage to a single degree here
uses regular vanishing, without the weight argument in §6.

The embedding prescription specializes those formulas to Harris–Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties* (2001),
III.1–2, pp. 90–91, 94–96 (Lemma III.1.2, level action and coefficient sheaf).
For the Lie determinant, inverse cocharacter and level conventions see Kottwitz,
*Points on some Shimura varieties over finite fields*, JAMS **5** (1992),
§§5, 16, 19, pp. 390–391, 430–431, 441–442. The Library identifies the reflex
structures by `harrisTaylorReflexStructure_cmConjugation` and the resulting
places by `harrisPlace_conjugatedBase`. Thus the count uses the conjugate
embedding while the original multiplicity representation retains `vθ`.
For a split rank-three check, keep the two physical factors `(w, w̄)` in that
order. For multiplicities `(2,1)` the ordinary test after inverse-opposite
transport has determinant valuations `(3−2,3−1) = (1,2)` there, the
multiplicities at the conjugate indices. This checks the local convention only.

## Statements

Both statements take totally real `E`, quadratic CM `F/E`, the imaginary
quadratic subfield and embedding defining `Φ`, central simple unitary data `D`
of rank parameter `n` with `A` finite over `ℚ`, Harris signature charts `C`,
and a small CM level `U`. The parameters include the tensor pullback and
coherence hypotheses, Picard and duality base change, polarization and Weil
transition hypotheses, rational integral adele comparison, finite étale
torsion, CM representability, dual scheme existence and geometry, and
geometric coarse rigidity at all small levels. The coefficient system `ρ`
is algebraic on a finite-dimensional space over a number field `K`.
Assume `A` is division, `3 ≤ n` or there is another real place besides the
distinguished one, `ρ` is absolutely irreducible, and the ordinary finite
adelic `πf` over `K` is admissible and absolutely irreducible. Quantification
over `λ | ℓ` uses derived categories for all level sheaves and the coefficient
module category in the two indicated universes.

For `d = n−1`, `CMHarrisKottwitzTraceIdentityStatement` asks for one signed
integer `a` and a finite set `S` of rational primes. Write `H i` for the
polynomials over `K_λ`, `j : K_λ → ℂ`, and `ι` for its restriction to `K`.
`CMHarrisKottwitzFrobeniusComparison` gives level unramifiedness in degrees
`0 ≤ i ≤ 2d` and, given the fixed-vector comparison in degree `i`, finiteness
and characteristic polynomial `H i` of geometric Frobenius on the Hecke
multiplicity space there. `CMHarrisKottwitzTraceIdentity` requires all mapped
polynomials to be monic and the following equality in `ℂ(X)`.

\[
  \prod_{i=0}^{2d} j(H_i)^{(-1)^i} = \iota(P)^a .
\]

* For each `λ | ℓ` there is an auxiliary `v | p`, `p ≠ ℓ`, with `j,H` and a
  monic `P` over `K` of positive degree satisfying both conditions. Above `2d`
  the fixed-vector comparison implies vanishing in each such degree.
* Take any `p₀ ∉ S` unramified in `F`, an unramified chart whose level splits
  off from the ordinary level, and a smooth local component `πp` in a tensor
  factorization of `πf`. If `a ≠ 0`, `πp` is spherical irreducible over the
  algebraic closure. For **every** `a`, each `θ`, square root and frame
  polynomial `P` at `θc`, and every `λ | ℓ` away from `p₀`, there are `j,H`
  satisfying both conditions at `vθ`. For a component failing the spherical
  irreducibility condition, the conclusion holds with `P = 1` for every `θ`
  and every such `λ`.

`CMHarrisKottwitzRegularMiddleDegreeStatement` adds regular highest weight.
For one `a` and all `λ`, the fixed-vector comparison in any degree other
than `d` implies vanishing there. Given all those comparisons including degree
`d`, nontriviality in degree `d` is equivalent to `a ≠ 0`. Outside a finite
`S` with the same local hypotheses, `a ≠ 0` implies spherical irreducibility
and the following Euler formula. For every frame polynomial as above and
`λ | ℓ` away from `p₀`, assume all fixed-vector comparisons, continuity at
level `U` in degree `d`, and finiteness of the corresponding level Hecke Hom.
The continuous representation `cmHarrisLambdaHeckeMultiplicityObjects` in
degree `d` has Euler polynomial `reverse ((P ^ a.natAbs).map (algebraMap K K_λ))`
at `vθ`.

## Conditional proof

`cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity` proves
`CMHarrisKottwitzRegularMiddleDegreeReductionStatement`. It retains `a,S`
from the virtual statement and applies `CMHarrisKottwitzRegularVanishingStatement`.
Every off-middle characteristic polynomial is `1` by monicity and degree zero.
At the auxiliary place `natDegree_pos_iff_of_alternating` now gives the
occurrence equivalence by identifying characteristic polynomial degree with
finrank. At the chart place `IsKottwitzFramePolynomial.monic_and_natDegree`
and positivity of each binomial factor in `kottwitzDim` give the required
monicity and positive degree. `eq_pow_natAbs_of_alternating` isolates the
middle polynomial. Injectivity of polynomial mapping along `j` descends the
identity to `K_λ`, and `hasEulerPolynomialAt_cmHarrisLambdaHeckeMultiplicityObjects`
turns it into the reversed Euler formula using the unramifiedness in the
Frobenius comparison. The two principal propositions are defined here.
