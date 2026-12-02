# The global Godement–Jacquet equation for a division algebra

`Langlands.Automorphic.DivisionZeta.DivisionGlobalZetaFunctionalEquationStatement`
states the functional equation of the global zeta integrals for the irreducible
summands of the canonical unitary quotient representation of a division unit group.

## Adelic data and normalization

Let `F` be a number field and `A` a finite-dimensional central division algebra over
`F`. The division hypothesis is that every nonzero element of the given nontrivial ring
is a unit. The proposition derives `IsSimpleRing A` and uses
`FiniteAlgebraUnits.isConnectedReductive` for the unit group scheme `G = GL₁(A)`.
The reduced degree `n = reducedDegree F A` satisfies `n² = dim_F A` by
`CentralSimple.reducedNorm_degree_spec`.

`adelicUnitEquiv` identifies `G(𝔸_F)` with the units of `B = 𝔸_F ⊗[F] A` via
`FiniteAlgebraUnits.affinePointsEquiv`. In `reducedNormAbs`, the norm on these units
is `CentralSimple.reducedNormUnits` followed by the normalized idelic absolute value
`IdeleAbsoluteValue.full F`. `adelicReducedTrace` is the scalar extension of
`CentralSimple.reducedTraceLinear`. For `ψ = CuspidalWhittaker.adelicCharacter F`, the
standard character of `𝔸_F/F`, the Fourier transform is

$$
\widehat\Phi(y) = \int_B \Phi(x)\,\psi(\operatorname{Trd}(yx))\,dx.
$$

The `IsSchwartzBruhat` predicate transports `RankinSelbergGlobal.schwartzBruhat`
along `rowCoordinates` in `Module.finBasis F A`. This is the span of products of an
archimedean Schwartz function and a locally constant compactly supported finite
function. The basis also transports `rectangleMeasure F 1 (dim_F A)` to the additive
measure `dx` on `B`. In these coordinates the rational lattice has covolume one.
The reduced-trace Gram matrix is invertible over `F`, so its adelic determinant
has absolute value one by the product formula. Thus `dx` is self-dual for this
pairing and character. This is the reduced-trace identification used in Weil,
Chapter XI §1, printed p. 202, and the covolume-one normalization of
Godement–Jacquet, §11, printed p. 158. At infinity the Library uses the character
with positive exponential sign. Godement–Jacquet's proof of Corollary 13.8 uses
its inverse. The two global transforms differ by `y ↦ −y`, and the central rational
element `−1` acts trivially on `[G]` and has norm one.

Both multiplicative integrals use `Measure.haar` on `G(𝔸_F)`. Its Weil compatibility
with the Haar measure on `A_G G(F)` and the canonical quotient measure is recorded
by `RestrictionSplitCentre.canonicalMeasure_isCompatible`. In local factorizations
one can use the restricted product of multiplicative Haar measures with volume one
on the integral unit groups at almost all finite places, as in Godement–Jacquet,
Lemma 12.5 and the proof of Corollary 13.8. The resulting global Haar measure differs
by a common positive scalar, which multiplies both zeta integrals.

## Coefficients and continuation

The proposition uses the actual right regular action `π` on
`L²([G]) = Lp ℂ 2 (canonicalMeasure F G)`, where `[G] = A_G G(F) ∖ G(𝔸_F)` denotes
the left quotient. The subspace `T` is a nonzero closed invariant subspace with no
proper nonzero closed invariant subspaces, as in `Analysis.IsIrreducibleSubrepresentation`.
For any two Hilbert vectors `u, v ∈ T` it takes `f(g) = ⟪v, π(g)u⟫`, with the inner
product linear in its second entry. The quantifiers therefore also admit compact-open
fixed vectors for the finite adelic group and smooth vectors for the archimedean
group, including the vectors used to form factorizable coefficients. The dual
coefficient is `f̌(g) = f(g⁻¹)`.

`zetaIntegral` is the Bochner integral over `G(𝔸_F)`

$$
Z(\Phi,s,f) = \int_{G(\mathbb A_F)} \Phi(g)f(g)|\operatorname{Nrd}(g)|_{\mathbb A_F}^{s}\,d^\times g.
$$

`IsZetaContinuation` requires absolute integrability for each `s` with `Re(s) > n`
and agreement there with a continuation that is holomorphic on that half-plane
and meromorphic on `ℂ`. This applies in their own variables to `Z(Φ,s,f)` and
`Z(Φ̂,s,f̌)`. Their continuations satisfy `Z(Φ,s,f) = Z(Φ̂,n−s,f̌)` as meromorphic
germs, using `FunctionalEquationComparison.MeromorphicEq`. This compares values
on a punctured neighborhood of every point. The exponent in (13.2) is unshifted.
Writing it as `s + (n−1)/2` gives the reflection `s ↦ 1−s` used in Corollary 13.8.

## Correspondence with the source arguments

For the cuspidal branch, equation (13.1) of Godement–Jacquet is the right regular
coefficient expressed as a quotient integral with the dual vector. Each irreducible
unitary summand has a unitary central character, trivial on `A_G`. Passing to that
character and integrating over the remaining compact idelic centre gives the
central-character quotient used in (13.1), with a consistent Haar scale. In the
division case `m = 1`, their cuspidal space is orthogonal to the automorphic character
lines (§10, printed pp. 143–144 and 146). Lemma 12.5 gives the bound `Re(s) > n` for the
Schwartz integrand, and a unitary coefficient is bounded. Theorem 13.8 gives the
entire continuation and the reflection on admissible cuspidal coefficients. The
operator argument following Proposition 13.9, printed pp. 182–184, extends the
coefficient identities to Hilbert vectors using bounds on vertical strips and
density. The proposition records meromorphic continuation uniformly for all summands.

On a one-dimensional summand the coefficient is a scalar times a unitary
character `χ` of `G(𝔸_F)` trivial on `G(F)` and `A_G`. Weil's proof of Chapter XI §2,
Proposition 2 splits the reduced norm parameter and applies Poisson summation on
`A ⊂ B`. As every nonzero rational element is a unit, the nonzero lattice terms
unfold to the zeta integral. Inserting `χ` exchanges it with `χ⁻¹` under inversion.
The zero terms are multiplied by the period of `χ` on the compact quotient
`G(F) ∖ ker |Nrd|`. For a split at `t = |Nrd| = 1`, the zero terms have Mellin
contribution proportional to

$$
\left(\int_{G(F)\backslash\ker|\operatorname{Nrd}|}\chi(h)\,dh\right)
\left(\frac{\widehat\Phi(0)}{s-n}-\frac{\Phi(0)}{s}\right).
$$

Here the translation determinant on the additive algebra is `|Nrd|^n` by
`CentralSimple.norm_eq_reducedNorm_pow`. The two terms exchange under Fourier
transform and reflection, and the character period vanishes when the character
on the norm-one group is nontrivial. Weil carries out the zero-term calculation
for the trivial character. The same calculation with this period is the character
branch, also reflected in Godement–Jacquet §12 after Lemma 12.14, equation (12.15).

## Sources

- R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, LNM 260 (1972),
  `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568`.
  The zeta integral and its reflection are (13.1)–(13.2) and Theorem 13.8,
  printed pp. 176–179 (PDF pp. 186–189). Corollary 13.8 and its factorization
  proof are on printed pp. 179–182 (PDF pp. 189–192).
- A. Weil, *Basic Number Theory*, 2nd ed. (1973), `weil-1973-basic-number-theory`,
  SHA-256 `32fff78f8ccc5d6378907941e26746c34e20fc3adf5096508844cfe8a301e33b`.
  Chapter XI §1 and §2, Proposition 2 and its proof, printed pp. 202–206
  (PDF pp. 219–223).
