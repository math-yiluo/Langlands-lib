# From a split pinning to the full lattice formula

`ChevalleyLieCoordinates` records a split pinning $p$ of a group over a
local field $l$, a `LeviCoordinates` identification of the characters and
roots with $D.X$ and $R$, and a Chevalley model for the based root datum of
$p$. The toral map realizes the specified character differentials via
`IsToralTangent` and `toralVector`. On the line indexed by $a$ take the
derivative of the pinned root parametrization at the standard tangent vector
of the additive group, multiplied by a scalar of order zero. The function
`expand` adds the toral vector to the sum of the root vectors with their
given coefficients. These are the coordinates used in both statements below.

## Inputs

`FacetChevalleyDescentStatement` concerns a chart $C$ normalized by words,
with `WaldspurgerGood N (ringChar k)` and $\operatorname{rank}_{\mathbb Z} D.X
\le N$. Take a finite Galois extension $l/F$ with extending valuation and
an $F$-embedding $j:l\to F^{\rm sep}$ over which the chart is rational.
Suppose also that every Galois automorphism fixing $j(l)$ takes each point
of the chart torus to a point of the chart torus by applying the automorphism
to its character values. The conclusion gives `ChevalleyLieCoordinates` on
$G_l$ whose expansion maps under $j_*$ to the chart expansion with the same
coefficients embedded by $j$.

`KPSplitChevalleyLatticesStatement` concerns a connected reductive group
with such split coordinates $c$ over a nonarchimedean local field $l$.
Assume a valid KP building assignment with unramified descent everywhere
and take apartment axioms for the group. For any rational toral position
$v$ the assertion gives a point $x'$ in the specified apartment and an
element $h\in G(l)$ such that at all rational depths $s$,
$$
  \operatorname{Ad}(h^{-1})c.\mathrm{expand}(X,z)
    \in\mathfrak g(l)_{x',s}
  \quad\Longleftrightarrow\quad
  \bigl(\forall\chi,\ \nu_l(X\chi)\ge s\bigr)
  \ \land\
  \bigl(\forall a,\ \nu_l(z_a)\ge s-v(a)\bigr).
$$
Here $v(a)$ abbreviates evaluation on the root and $\nu_l$ uses the
normalization of $l$ itself.

## Reduction

`facetTameSplitFullLattice_of_chevalley` proves
`FacetTameSplitFullLatticeStatement` given the two inputs. For a chart
realizing a transport, `Chart.RationalOver.torus` supplies the hypothesis
on character values in the first statement. Choose the resulting $c$.
Apply the second statement once at $ev$. For any $Y\in\mathfrak g(l)$,
`Chart.RationalOver.exists_coordinates` gives $X,z$ over $l$ describing
$j_*Y$. By compatibility of the expansions and `lieAlongEmbedding_injective`,
$Y=c.\mathrm{expand}(X,z)$. Apply `Chart.splitBound_expand_embedding_iff`
to the geometric expansion. Its thresholds coincide with those of the
split formula at $s=ed$ because $ed-(ev)(a)=e(d-v(a))$. This argument
does not need the position or tameness hypotheses of the conclusion.

## Origin of the inputs

The first statement isolates the pinning comparison implicit in the
description of `FacetTameSplitPointStatement` in `FacetTameSplitPoint`.
The normalization condition comes from `Chart.FromWords` in `FacetChart`
and `Chart.NormalizedBy` in `FacetNormalization`. The root maps used here
are `SplitPinning.chevalleyRootParametrization` in
`GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates`. Their
simple derivatives are the pinned vectors by
`SplitPinning.chevalleyRootParametrization_derivative`. The order-zero
freedom allows changes of sign without changing a valuation condition.

The second statement formulates the split Lie lattice description of
T. Kaletha and G. Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
§§13.3.1 and 13.3.3, printed pp. 470–471, in terms of the choice of
apartment in a KP building assignment. The conjugation by $h$ accounts for
that choice. Both inputs are internal statements. The proof in this module
is the implication from them to the full lattice formula.
