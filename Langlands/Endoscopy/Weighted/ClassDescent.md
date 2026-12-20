# Refinement of the individual transfer terms

`Unramified.ClassDescentStatement` is a conditional form of the
passage from (2) to (5) and (6) in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, pp. 153–155. It uses the integral
comparison of §4.4, p. 144, after clearing the component order.

For each [surviving twist](SurvivingClasses.md) `SCRefinement`
specifies a rational Levi, a covering map, a projection on Lie
points and representatives of a stable class. The projection
is equivariant and injective on that class. The
[simply connected orbit theorem](SimplyConnectedOrbits.md)
gives representatives on the projected class and finiteness of the
refinement using a subgroup acting trivially and the specified
finite index. For the orbit index \(c\) over \(x\), write \(a\)
for `scOrbitTransporter`. The projected point is \(a^{-1}X_{\rm sc}a\).
`ClassDescent.classes` identifies the pairs \((x,c)\) with the
indices of each [Lie row](DescentRows.md), and `points` requires
the embedded point to be the one in that integral.

In the right conjugation convention of `TwistedSpace`, `integral`
multiplies the original integral by \(\omega(g_q)^{-1}\), while
`factor` multiplies the original transfer factor by \(\omega(g_q)\).
`component` proves that their product is the original transfer term
multiplied by its component order. It uses `index_eq` and the
nonvanishing of the order and character.

Two comparisons at representatives are hypotheses.

* `IntegralExpansion` expresses the transported connected-quotient
  integral as the sum over \(c\) of \(\omega(a)\) times the
  Levi-weighted sum of discriminant-normalized Lie integrals.
* `FactorExpansion` identifies the transported factor times
  \(\omega(a)\) with \(\kappa_y\) times the factor of the same Lie
  index. The multiplier is independent of \(x,c\) and the Levi.

`refined_term` distributes the two sums and combines these hypotheses
to replace the component-weighted group summand by the sum of Lie
terms times \(\kappa_y\).

The statement asks for the fibre formula `Groups` at all original
matching labels. In general the rows are indexed by \((y,L)\) and
carry the additional scalar \(\kappa_y/n\). `scaled_cancels` preserves
the adjoint cancellation criterion under this change. If every
\(\kappa_y=1\), the second conclusion uses the original rows and
the averaging in `Groups` itself. No conclusion about the
absolute normalization, geometric realization of the class data,
or validity of either input comparison is implicit in the statement.
