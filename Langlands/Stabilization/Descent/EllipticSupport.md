# Vanishing at a nonelliptic parameter

`EllipticSupportStatement` gives case (2) of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.3.7, p. 794.
The comparison is between the invariant coefficient and the expansion
using the auxiliary stable distributions of VII.3.2–3.3, pp. 788–790.
`Good` expresses $S(X)\subseteq V$ with the ramified places already in $V$.

The following inputs specify the geometric identifications for this result.

* `SplitCoordinates` uses a central split torus of a group $H$ mapping
  into the ambient group. Its integral cocharacters are mapped additively to
  rational cocharacter coordinates. They span the fixed centre of a pair
  representing $X$. A cocharacter central in the ambient group must have
  Weyl-fixed coordinates. These are the parts of the centre comparison
  of VII.1.1–1.2, pp. 750–751 and 756, needed in this direction.
* `RationalCoordinates` uses the stable centralizer of a rational point.
  `RationalEllipticity` assumes the support condition in VI.2.3 (5),
  p. 626, for each rational coefficient at good parameters. Geometric
  ellipticity here uses `TwistedElliptic.IsElliptic`, with a common split
  component for the stable centralizer and the twisted ambient centre.
* `SplitModels` uses the connected centralizer model in each quasi-split
  inner occurrence. It also includes `Cocharacters.Comparison` for every
  endoscopic map, as in VII.1.7 (2), pp. 764–765.

Under these hypotheses, any `Contributor` forces ellipticity of the
original parameter. Independently, a nonzero invariant coefficient at a
good parameter forces ellipticity using the rational hypotheses, as in
VII.1.9 (2), p. 768. With the local diagrams, outside comparisons and
descent germ hypotheses of `ExpansionSupportStatement`, both sides vanish
at every good nonelliptic parameter. The result leaves the construction of
the coordinate systems and the rational coefficient support as inputs.
