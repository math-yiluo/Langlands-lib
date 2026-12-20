# Centralizer tori under restriction of ambient roots

`RestrictedChartStatement` concerns a single ground field $F$, a toral point $X$
over its separable closure and a `ParameterRestriction` $R$ from an ambient
root datum $D$ to $H$. The character identification $R.e$ goes from $H$ to $D$.

* For a chart $d$ at $X\circ R.e$ with the restricted action, the composite
  $d\circ R.e^{-1}$ is a chart at $X$ with the original action.
* Suppose that $X$ is regular for $D$ and the order of the Weyl group of $D$
  is a unit in the separable closure. For any two charts $e,d$ at $X$ on
  field tori $T,U$, there is a unique $F$-isomorphism $f:T\to U$ whose
  geometric pullback takes $d(\chi)$ to $e(\chi)$ for every $\chi$.

This is an internal comparison for the induced Lie integrals. The first part
uses the common Levi Weyl subgroup and the agreement of the two actions modulo
it in `ParameterRestriction`. For the second, `toralRegular_free` forces the
two Levi Weyl twists in `ToralChart` to coincide. Full faithfulness of the
absolute character functor on groups of multiplicative type then realizes the
change of coordinates over $F$. Existence of a chart for a particular
centralizer is a separate geometric input.
