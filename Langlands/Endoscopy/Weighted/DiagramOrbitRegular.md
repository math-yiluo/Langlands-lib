# Regularity on the geometric quotient torus

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, p. 151
uses the quotient \(T/\theta\) in the sequence of isogenies defining
\(j_*\). The Lie parameter used in §5.4, p. 152 is regular in the ambient
group. This module derives the group-side root test used in passing to
that parameter. The point of the quotient torus may be geometric, as
happens when a central cocycle enters the rationality condition.

Work over a nonarchimedean local field of characteristic zero with the
original pinning of a twisted Levi model. For `OrbitCoordinates` relating
the original and diagram root data, `quotientValue` evaluates the diagram
characters through the given identification with the character lattice
of the geometric reference quotient.

* `ToralRegular.empty_split` assumes the fixed tangent space at each torus
  lift of the given conjugacy class lies in the Lie algebra of the pinning
  torus. For any one such lift and any homomorphism from a split torus
  into that torus, the translated fixed space has no nonzero weights.
  A weight vector would pull back through the inclusion to a weight vector
  in the torus Lie algebra, where commutativity rules this out.
* `OrbitCoordinates.regular` takes this toral regularity, a lift of the
  pinned action, `DiagramTwistedSupportStatement`, an ambient diagram and
  a split torus mapped to the pinning torus. A lattice isomorphism must
  identify its cocharacter map with the transported fixed inclusion.
  If the quotient point represents the given class up to conjugation,
  `quotientValue` satisfies `DiagramGroupRegular`.

Indeed, the cocharacter map is injective with image the fixed lattice.
Lift the quotient point geometrically. The signed support formula applies
to its translate and the fixed weights are empty by the first result.
Pulling a norm character back through the quotient and the pinning chart
gives the orbit sum, with the same value at the lifted point. Reindexing
the roots preserves the half-root test and hence the sign. Equality to
that sign would give an element of the empty weight set.
