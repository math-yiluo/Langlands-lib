# The elliptic quotient at a proper Levi datum

Arthur, *A stable trace formula III*, §3, p. 36, uses the vanishing
of the elliptic unipotent coefficients of (3.5) for $M'\ne M^*$.
Here we obtain a conditional version on the quotient by induced
distributions. We use the regular elliptic comparison on the
source modelled on Arthur, *On the transfer of distributions.
Weighted orbital integrals*, §10, Proposition 10.3(a), pp. 102–104.
In this approach the individual stable form is related to the
source comparison by the subtraction of *A stable trace formula I*,
§6, (6.2)–(6.3), pp. 83–84, together with a descent hypothesis on
the family of weighted integrals.

## Hypotheses

Let $M$ be a proper source Levi of $X$ over a nonarchimedean local
field of characteristic zero. Take an inner quasi-split triplet,
comparison inputs $C$, germ centres $D,U$ and row laws. In
particular, `C.descends` requires that a tuple of stable geometric
inputs whose ordinary transfers sum to zero have zero sum of the
individual weighted integrals. This factorization hypothesis is
additional to those used to expand `properDatumIntegral`.

Assume coherent measures on $M,X$, Levi covers of both spaces with
the ambient cover finite, induced comparison rows on the cover of
$M$, and local induction for comparison. Assume also

* the source comparison on ambient-regular elliptic rows of $M$ on
  tests in `X.elliptic`,
* the joint equisingular expansion for the endoscopic and invariant
  integrals, and generation of the distributions at $D$ by
  `cuspidalComparisonGenerators`,
* `FibreGermMap` on the whole family of Levi data and
  `RationalGermCuts` on the source.

Choose an elliptic datum $e$ of this family with parameter outside
the Levi parameter centre. Write $q$ for the index map in its stable
quotient and $d$ for the map to the source parameter space. Set
$V=d^{-1}\{D.c\}$ and $\Omega=d^{-1}(\text{equisingularValues})$.
Let $K$ be the filter `equisingularNear` at $V$ restricted to
support in $\Omega$. For the ordinary Shalika projection $p$ at
$V$ assume the expansion of $S=$ `properDatumIntegral` with
diagonal $S\circ p$ and top $h$ supported at $U$, test by test
along $K$. `ProperDatumGermExpansionStatement` describes sufficient
conditions for this expansion.

## Conclusions

On all stable geometric inputs $S$ equals the negative of the source
weighted defect after dual transfer. The top $h$ takes values in
`parabolicFibre` at $U$ in each of the following senses.

* The assertion holds eventually along $K$.
* It holds on regular evaluations with parameter in $\Omega$
  sufficiently near $V$.
* For each $c\in V$, it holds on the whole stable fibre over every
  sufficiently close $a\in\Omega$.

In all three cases each coordinate outside any subset of a fibre
basis spanning a space containing the induced part is zero. To
interpret this as the elliptic unipotent assertion one still needs
the central translate of the unipotent fibre, an adapted basis,
the geometric identifications of the permitted parameter values
and the stated comparison and descent inputs.
