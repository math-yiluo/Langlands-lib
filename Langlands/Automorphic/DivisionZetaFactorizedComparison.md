# Comparison of two factorized global division zeta equations

Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales
simples p-adiques* (1984), B.1.e, printed pp. 80–81, compare two
instances of the global functional equation of Godement and Jacquet,
*Zeta Functions of Simple Algebras*, LNM 260 (1972), Theorem 13.8,
printed p. 179. As in the proof of Corollary 13.8, printed pp. 180–181,
the tests and coefficients factor, and the factors outside a finite
block of places are identical for the two summands, so they cancel. This
module proves that cancellation step. The global functional equation is
a hypothesis.

## Statement

Let `A` be a central simple algebra over the number field `F`, of
reduced degree `n = reducedDegree F A`, and let
`G = FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`. Let `S` be a
finite set of finite places, and let
`C = finiteFactorComplement F G (finitePlaceSelection F S)` be the
subgroup of adelic points with trivial components at `S`. Every adelic
point considered below has the form `g = insertFiniteFactors z · k`, with
`z = (z_p)_{p ∈ S}`, `z_p ∈ G(F_p)`, and `k ∈ C`. The point `z_p` is
read in `F_p ⊗_F A` through `finiteUnitChart`.

`DivisionZetaFactorizedComparisonStatement F A S` assumes the global
functional equation `DivisionGlobalZetaFunctionalEquationStatement` and
that every nonzero element of `A` is a unit. It concerns two closed
irreducible subrepresentations `T 0`, `T 1` of
`L²([G]) = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)` for the
canonical right action. For `i = 0, 1` it takes vectors `x i, y i ∈ T i`,
Schwartz–Bruhat functions `Φ i` on the adelic algebra, and the following
data indexed by `p ∈ S`: one additive Haar measure `μ_p` on
`F_p ⊗_F A`, one nontrivial unitary character `ψ_p` of `F_p`, local
functions `φ i p` and `f i p` on `F_p ⊗_F A`, and rational functions
`R i p` and `Rd i p`. It also takes functions `a`, `ad` and `b` on `C`,
the same for both `i`. The hypotheses are:

- `R i p ≠ 0`. Moreover `R i p` is the shifted rational continuation
  (`HasShiftedSimpleZetaValue`, with `q_p` the residue cardinality and
  the normalized absolute value) of the local zeta integral of `φ i p`
  and `f i p` for `μ_p`. `Rd i p` is the shifted rational continuation
  of the local zeta integral of the Fourier transform
  `simpleFourier ψ_p n μ_p (φ i p)` and of `v ↦ f i p (v⁻¹)`. Here
  `Ring.inverse` gives the inverse on units and zero elsewhere.
- `f i p v = 0` and `f i p (Ring.inverse v) = 0` whenever `v` is not a
  unit.
- At every `g = insertFiniteFactors z · k`, with `u` the corresponding
  unit of the adelic algebra:
  `Φ i (u) = (∏_p φ i p (z_p)) · a(k)`,
  `fourier F A (Φ i) (u) = (∏_p φ̂ i p (z_p)) · ad(k)` with
  `φ̂ i p = simpleFourier ψ_p n μ_p (φ i p)`,
  `coefficient (x i) (y i) (g) = (∏_p f i p (z_p)) · b(k)` and
  `coefficient (x i) (y i) (g⁻¹) = (∏_p f i p (z_p⁻¹)) · b(k⁻¹)`.
- Every meromorphic continuation `Z` of the global zeta integral of
  `Φ 0` and `coefficient (x 0) (y 0)` (`IsZetaContinuation`) has a
  point where it is analytic and nonzero.

The conclusion holds for all sufficiently large real `t`:

`∏_{p ∈ S} Rd 0 p (q_p^{-(1-t)}) / R 0 p (q_p^{-t}) = ∏_{p ∈ S} Rd 1 p (q_p^{-(1-t)}) / R 1 p (q_p^{-t})`,

where each rational function is evaluated at `spectralPoint q_p`.

`divisionZetaFactorizedComparison` proves the same claim with the
hypotheses as explicit arguments, and
`divisionZetaFactorizedComparisonStatement_holds` proves the statement
from it.

## Proof

The global functional equation gives, for each `i`, meromorphic
continuations `Z i` of the direct zeta integral and `Zd i` of the dual
integral of `fourier F A (Φ i)` with the coefficient `g ↦ coefficient
(x i) (y i) (g⁻¹)`, with `Z i (u) = Zd i (n - u)` as germs.
`divisionZetaFiniteBlock`, applied to the measures `μ_p`, gives one Haar
measure on `C`. For `Re(u) > n` it factors each of the four global
integrals as the product of the local zeta integrals over `S` times an
integral over `C`. The two direct integrals have the same factor over
`C`, built from `a` and `b`, and so do the two dual integrals, built from
`ad` and `b(k⁻¹)`. Writing `u = s + (n - 1)/2`, these factorizations hold
on a right half-plane in `s`. `divisionZetaShiftedComparison` then
cancels the common factors and gives the equality of the quotient
products.
