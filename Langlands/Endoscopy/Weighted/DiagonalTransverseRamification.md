# Inertia for transverse sections

Consider a section tuple transverse to the reduced discriminant and a
closed point on the normalization of the first cover chart. Assume the
point lies away from the distinguished fibre. Write $q$ for its ideal
and $p$ for the contraction on the cover chart.

`chartResultant` evaluates the complementary factor in the reduced
discriminant. The reduced discriminant of the tuple is the product of
the endoscopic discriminant and this resultant. By
`DiagonalPencil.SimpleSections.simpleAway` that product avoids $p^2$.
If it belongs to $p$, primality puts at least one factor in $p$. Only
one can belong, and that factor must have a simple zero. This proves
`Transverse.chart_cases`.

Assuming the ambient Weyl order is a unit, `FiniteLift.transverse_cases`
gives the following consequences over the cover field.

* Away from the reduced discriminant, the reduction is regular and
  inertia is trivial.
* At an endoscopic zero, the resultant is nonzero modulo $p$. The
  endoscopic zero is simple, so inertia is nontrivial and the ramification
  index is even by the pairing of opposite roots.
* At a resultant zero, the endoscopic discriminant is nonzero modulo
  $p$. The endoscopic regularity criterion gives trivial inertia and
  ramification index one.

In particular `transverse_inertia_iff` identifies trivial inertia with
nonvanishing of the endoscopic discriminant modulo $p$.
