# Comparing the ordinary expansions at a common level

`OrdinaryHyperspecialStatement` connects the ordinary coefficient
induction with `HyperspecialIndependenceStatement`. Its sources are
James Arthur, *A stable trace formula I. General expansions*, §8,
(8.1), (8.2) and (8.7), and §10, (10.11) and Corollary 10.4.
The comparison concerns the large-$V$ case of the untwisted property
described in `HyperspecialIndependence`.

## Ordinary hypotheses

`LargeSetting` specifies an ordinary family, its solution and level
systems, and a member $x$ of the set of settings under consideration.
It assumes $V_{\rm ram}\cup V_{\rm fund}\subseteq V$ at $x$. The
family has the local inputs of `OrdinaryLevelInductionStatement`.
For each proper auxiliary setting it has closure, product support with
the stable first-factor condition, and the elliptic comparisons on the
auxiliary group and its proper Levis. At $x$ it has the product and
elliptic hypotheses and the stable second-factor condition of
`OrdinaryStableRowsStatement`. The coefficient family `C` is taken
from this ordinary solution.

## Matching individual coefficients and local functions

An `EllipticTable` records data at a common enlargement $S$. The labels
$a$ index a collection of coordinates $\delta_a$ over a fixed part $p$.
The label `none` represents $G$ with weight $1$, and `some j` a proper
Levi with its Weyl ratio. Write $\ell$ for a stable bounded class on
$S\setminus V$. The table records the full group elliptic coefficient
at $\delta_a\ell$ and, separately, the proper Levi elliptic coefficients
at $\nu\ell$ and the adjoint restriction coefficients $r_{aj\nu}$.
The latter are masked by the induced stable domain as in
`OrbitalLevis.stableTerm`. Thus `bS` for a proper Levi is

$$
\sum_{\nu\in\operatorname{supp}r_{aj}}
   r_{aj\nu}\,b^{M_j}_{\rm ell}(\nu\ell).
$$

`Realization` identifies the proper Levis, weights and restriction
coordinates with the ordinary ones. Each `BoundedRow` gives an injection
of bounded classes, a finite set `cls` of stable elliptic classes covering
the nonzero summands, and the separate identifications of the elliptic
coefficient and local value there. The same finite set for one $a,j$
works across the finite restriction support. For the full group the local
value is the unit evaluation, identified with the transferred integral
of (8.1). The full pair is quasi-split and unramified, and the trivial
datum has just its identity extension. For proper Levis the inputs
identify the prescribed functions of the level induction with the
recursively defined $s_M^G$. These support and identification hypotheses
are explicit. They concern individual indices and values at $S$.

## Conclusions

For one family, `Expansion` gives vanishing outside the stable basis.
For each part and every sufficiently large $S$, any such realization
gives the finite formula

$$
b^G(\delta_a)=\sum_M w_M
  \sum_{\ell\in{\rm cls}(a,M)}
    b_S(a,M,\ell)\,s_M^G(\ell).
$$

The threshold is independent of the label set and the realization.
Both the formula and the vanishing are conclusions of the ordinary
hypotheses.

For two families `Comparison` uses `HyperspecialIndependenceStatement`.
The test space is common and an equivalence identifies the stable basis
elements in the part as linear forms. For arbitrarily large $S$ the
families must admit a common table and expansions (8.1), with a bijection
of bounded classes preserving the normalized transfer factors and weighted
orbital integrals. The resulting invariant blocks minus proper transfers
agree as linear forms on the test space. The construction of the transport
from specific subgroups, the choice of common enlarged data and passage
to sets omitting fundamental lemma exceptions lie outside this assertion.
