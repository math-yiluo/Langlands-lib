# Torus measures for representatives of a matched tame orbit

`TameCentralizersStatement` derives the local measure comparison from two
independent choices of representatives. The setting is a nonstandard
isogeny $\psi$ with common finite action $\rho$ and Levi pair $M$. Fix a
local field $F$ with residue field identified with $k$, a tame frame $E$
and a homomorphism $\pi$ from the absolute Galois group into the common
action group. Write $K$ for the subfield `E.tameField` of $F^{\rm sep}$.
`E.geometricPoint` includes all character values in $F^{\rm sep}$.

Assume `GoodPrime` at the residue characteristic, which excludes divisors
of both character indices. Assume also `ToralUnits` over $K$ and that
both ambient Weyl group orders are invertible in $K$. Let $j$ be an
equivalence satisfying `MapsToralOrbits` over $K$. Take $X,Y$ with
$j([X])=[Y]$ and $X$ ambient regular. For affine tori $T,U$ over $F$,
suppose the respective character charts $e,d$ satisfy `ToralChart` at
the geometric points of $X,Y$. This asks for the Levi Weyl twist of
the pinned action and rationality of the point in each chart.

There is a unique $w$ in the second Levi Weyl group with the following
properties.

* $Y=w\cdot JX$, where $J$ is `toralTransport` and the action precomposes
  the character argument with $w^{-1}$. In particular the chart for $JX$
  is $d\circ w$. In $e,d\circ w$ the rational comparison intertwines
  Galois actions.
* The reduction masses in the original charts $e,d$ agree. There exist
  reduction measures $\mu_0,\nu_0$ for these charts that satisfy
  `PairedHaar` for $e,d\circ w$. Every pair matching in those aligned
  charts has the form $c\mu_0,c\nu_0$ for a common positive real $c$.

The statement combines the regular Weyl orbit description in Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales pondérées*,
§7.1, pp. 1810–1811, with the rational comparison and Haar convention
of Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
§17, especially Remark 17.7, pp. 172–174. The reduction normalization is
the one specified in `ReductionHaar`. The change of chart conjugates the
inertia action and hence preserves its fixed dimension. This explains
why the original reduction measures enter the conclusion. The statement
assumes the individual torus charts and concerns a single field. It
does not identify orbital integrals across fields.
