# Restricting the compact numerator and killing wall distributions

This is a conditional analytic reduction for the Laurent construction of
`CompactExtremalCoefficient`. Its three general propositions are explicit
inputs. `compareCoefficients` proves the bridge using all three.
The statements come from Fourier decay on a torus, a cutoff argument and
Vandermonde cancellation, as detailed below.

## Coordinates and normalization

In `Langlands.Endoscopy.Real.CompactExtremal`, `Angles n` is $\mathbb R^n$,
`circlePoint` maps $x$ to $z_i=\exp(ix_i)$ and the test functions are
smooth and $2\pi\mathbb Z^n$-periodic. `average` uses Lebesgue measure on
$[0,2\pi]^n$ divided by $(2\pi)^n$. `Functional` uses linear maps on all
functions of $x$. Only actions on smooth periodic tests matter, and such a
linear functional can be extended algebraically from their subspace.
`Regular` requires unit absolute values and pairwise distinct squares.
`OffWalls` means the test vanishes locally around each point with a
collision of squares. The walls thus include both equal and opposite pairs.
Write $Q=\texttt{wall 1}$, $D=\texttt{wall 2}$, $r=\texttt{rho n}$.
The function `probe L v` is $D^L z^{-v}$.

For a compact character expansion with coefficients $a(k)$, let $T$ denote
the distribution with numerator $D\sum_k a(k) A_{k+r}$. The first $D$
will clear the regular denominator. `RegularRestriction a χ` requires that
on every test $f$ off the walls the integrals of the individual numerator
terms against $f$ sum unconditionally to the integral of $D A_r\chi f$.
This is a substantive local input about the twisted character on the
compact chart. In passing from a central distribution on the compact group
to this formula one uses character expansion and Weyl integration. With
probability Haar measures the eigenvalue density is $|A_r|^2/n!$.
On the regular support one can average $n!D f/\overline{A_r}$ over
permutations and extend by zero near the walls. Pairing with a central
character then gives the displayed angular pairing. Identifying the compact
expansion with the restriction of the ambient character there also needs
justification, for instance by regularized traces localized to this open
set. No global restriction through singular points is assumed.

## The three inputs

* `SeriesStatement` starts with the polynomial bound `Growth` of degree
  $p=\binom n2$ on $a$. It asks for `Expansion` on smooth periodic tests,
  `OrderAtMost` $d=p+n+1$, and the Fourier evaluations
  $T(D^L z^{-v})=\texttt{spectralCoeff L a v}$. For the order estimate,
  expand the finite product $D$ and each determinant. Their frequencies
  are permutations of $k$ plus bounded translations. Integrating $d$
  times by parts in a largest coordinate bounds each pairing by a constant
  times the common derivative bound through $d$, times
  $(1+\lVert k\rVert_1)^{-d}$. The finitely many low frequencies use
  the bound on the test itself. The remaining majorant has exponent
  $-n-1$, summable on $\mathbb Z^n$. Orthogonality on the specified
  cube leaves exactly the subset and inverse-permutation rule. The order
  is uniform in $m$, although its norm constant may depend on $a$.
* `WallExtensionStatement` treats a functional of order at most $d$
  agreeing with a smooth periodic density $F$ away from the walls. It asks
  for equality on every probe with $L>d$. To see why this suffices even at
  intersections, subtract the density and cut the test off where
  $|D|\leq\epsilon$ using a smooth function of $D/\epsilon$ supported
  in $|D|\leq 2\epsilon$ and equal to one on the smaller tube.
  The difference functional sees only this inner part. A derivative of
  order $j$ of the cutoff costs $O(\epsilon^{-j})$. Differentiating
  $D^L$ at most $k$ times leaves at least $L-k$ undifferentiated factors.
  On the tube the product estimates through order $d$ are therefore
  $O(\epsilon^{L-d})$, tending to zero. The argument uses the whole zero
  set of $D$ and needs no disjointness of walls.
* `PolynomialStatement` asks for the nonzero denominator and the identity
  $D A_r\,\texttt{regularRatio}=z^r A_m Q$ on regular points. This is
  the Vandermonde calculation in `CompactExtremalCoefficient.md`. It also
  asks for smooth periodicity and the Fourier integral of the resulting
  polynomial times any scalar. The finite expansion and character
  orthogonality yield `geometricCoeff` by the same inverse-permutation rule.

## The checked implication

`compareCoefficients` takes `Growth`, `RegularRestriction` and the regular
formula $\chi=c(\prod z_i)^{n-1}A_m/A_{2r}$. For a test off the walls,
uniqueness of `HasSum` identifies $T$ with the regular pairing. At a wall
the test vanishes and elsewhere cancellation gives the smooth density
$c z^r A_m Q$. The proof applies `WallExtensionStatement` with
$L=\texttt{clearingPower n}=d+1$, then the two Fourier evaluations.
Thus the spectral coefficient equals $c$ times the geometric one at every
frequency. Here $c$ includes any geometric phase. The argument leaves
all three inputs and the compact restriction to be established independently.
