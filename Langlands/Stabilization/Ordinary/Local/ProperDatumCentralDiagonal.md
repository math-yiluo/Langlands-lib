# The stable diagonal for a proper datum on restricted tests

`ProperDatumCentralDiagonalStatement` treats the case $M'\ne M^*$
of Arthur, *A stable trace formula III*, §3, (3.5)–(3.7),
pp. 35–36, with the local comparison on pp. 37–38. The
individual stable form uses the subtraction in *A stable trace
formula I*, §6, (6.2)–(6.3), pp. 83–84. The additional formula
in source coordinates follows from factorization through
transfer. The central restriction on the test at the ambient
fibre is implied by $\mathcal H^0$ in III, pp. 27–28, given
the identification of the parabolic span in
`ParabolicGermTestsStatement`.

## Inputs

Use an inner triplet over a nonarchimedean local field of
characteristic zero, a proper Levi $M$ of $X$, germ centres
$D,U$ on $M,X$, and comparison inputs $C$. These include
`C.descends`, the factorization of the sum of weighted
integrals through the sum of transfers on stable geometric
tuples. Choose a Levi datum $e$ in this system with parameter
outside the fixed parameter centre. Write $\tau$ for its dual
transfer and $S$ for `properDatumIntegral`.

* For `ProperDatumEllipticSupportStatement` take coherent
  measures, row laws, Levi covers with finite ambient cover,
  induced comparison rows, local comparison induction, the
  equisingular expansion of both weighted integrals and the
  spanning condition by `cuspidalComparisonGenerators`.
  The regular comparison hypothesis on cuspidal tests at
  points elliptic in $M$ and regular in $X$ is modelled on
  Arthur, *On the transfer of distributions. Weighted orbital
  integrals*, §10, Proposition 10.3(a), pp. 102–104.
* Take compatible stable fibre maps for the Levi data and
  rational cuts over the equisingular values. On the chosen
  auxiliary space let $q$ be the stable parameter, $V$ the
  inverse image of the centre of $D$, and $\Omega$ the inverse
  image of the equisingular values. Write $K$ for the filter
  `equisingularNear` at $V$ restricted to support in $\Omega$,
  and $p$ for the Shalika projection at $V$.
* For `ProperDatumGermExpansionStatement` take local induction
  for germ pairs and an invariant expansion with intermediate
  sum indexed by these pairs and top germ $g$. Take
  `TargetGermCharts` for the ambient rows of $e$, and
  `ProperDatumGermRows` for the projected intermediate terms.
  These hypotheses include the ambient expansions and the
  compatible lifts for reindexing their intermediate terms.

## Consequences

The source distribution fibre at $D$ is finite dimensional.
The auxiliary germ dual $W$ at $V$ is the sum of the stable
fibres over $V$. There is a linear map $\varepsilon$ to auxiliary
tests representing $S(-)(f)$ on $W$ for every ambient test
class $f$.

Suppose that $f$ is locally cuspidal at $U$. Eventually on
$K$ the top `properDatumGerm` vanishes at $f$ and
\[
 S(\delta)(f)=S(p\delta)(f)=\delta([\varepsilon f]).
\]
Near each point of $V$ the representation holds on the entire
stable fibre of each nearby allowed parameter. On regular rows
$r_j$ approaching $V$ with $q(j)\in\Omega$, any finite basis
$b$ of $W$ gives the eventual expansion
\[
 S(r_j)(f)=\sum_k[p(r_j)]_{b,k}S(b_k)(f).
\]
For any finite basis $a$ of the source fibre there is also,
eventually on $K$, the formula
\[
 S(\delta)(f)=\sum_k[D.\mathrm{ordinary}(\tau\delta)]_{a,k}
                 \bigl(-\mathrm{weightedDefect}(C)(a_k)(f)\bigr).
\]
This formula requires no basis of $W$. The neighbourhoods may
depend on the test. If $q^{-1}\Omega$ detects germ vanishing
at $V$, agreement of an auxiliary quotient test with $S(-)(f)$
on the indicated nearby regular rows is equivalent to agreement
on all of $W$. Detection is a separate hypothesis for this
last assertion.
