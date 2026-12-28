# Arthur weights for one and two Lie algebra tests

Waldspurger, *Une formule des traces locale pour les algèbres de Lie
p-adiques* (1995), III.1, p. 48, and V.1, p. 61, uses exponential
\((G,M)\)-families for the one-variable orbital integral and the
two-variable term of the geometric expansion. `ArthurWeightsStatement`
is a derived assertion about these families in relative coordinates.

Take affine groups locally of finite type over a nonarchimedean local
field and the untwisted specialization of `TraceFormula.Local.ArthurHeights`.
This datum supplies the root set \(R\), Levi space \(a\), rational
parabolic charts with common compact subgroup, projection of logarithmic
character values, and positivity along adjacent chambers. The heights are
specified on every Iwasawa decomposition. A chamber \(P\) is recorded by
its positive roots in `GMFamily.parabolics R a`. The opposite chamber is
\(-P\), obtained by negating each of these roots.

Write \(H_P(g)\) for `chamberHeight A g P`, the height in the relative
space included into \(a\). Values off the chambers are set to zero.
`arthurOne A x` and `arthurTwo A x y` apply `Weighted.twistedWeight`
respectively to
\[
  P\longmapsto H_P(x),\qquad
  P\longmapsto H_P(y)-H_{-P}(x).
\]
The second height is `pairHeight A x y`. For a height \(H\) this convention
uses the family \(\exp(-i\Lambda(H_P))\) and `limUnder` at zero of the
chamber sum on the regular set. The relative coordinates discard the
common central component. The hull formula `Weighted.WeightHullStatement`
uses the orthogonal projection of the negative heights to the relative
space and its Euclidean volume.

The assertion asks for positivity of both sets of negative heights,
the family property of both exponentials and invariance of the weights
under left multiplication by the Levi image of the base chart. In the
two-variable case the translations can be chosen independently. The
assertion applies to supplied height data. Using it for a particular Levi
requires identifying the chart embedding and the chamber indexing,
including opposition, with the geometric ones. It does not assert
existence of the charts or convergence of orbital integrals.
