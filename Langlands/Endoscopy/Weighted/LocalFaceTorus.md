# Comparison through the pinned tori

The local restriction of ordinary terms in Halleck-Dubé, Lemma 16.14,
equation (16.2.2), p. 154, uses one system of toral parameters. This
module derives two consequences of a common choice of tori for the
base Levis in `LocalFaceEmbedding`.

`LocalLevi.FaceEmbedding.Torus` specifies a rational isomorphism of the
pinned tori above the base Levi isomorphism. It requires pullback of
geometric characters to act by the indicated integral lattice
identification $d$ in the chosen weight coordinates.

* `Torus.restrict` restricts a rational Levi character to the pinned
  torus. Transporting the character to the smaller model by the inverse
  Levi isomorphism gives the same weight after applying $d$. This uses
  compatibility of base change with precomposition and the commutative
  square of torus inclusions.
* Suppose the two geometric toral points satisfy $X(d\chi)=X'(\chi)$
  for every weight $\chi$. The differential carries the first lifted
  tangent vector to the second because geometric characters separate
  the tangent vectors of a split torus. Composing with the inclusions
  compares the two diagonal vectors. `Torus.correspond` takes geometric
  diagonalizers for the chosen base vectors and multiplies the second
  on the left by the inverse of the mapped first diagonalizer. This gives the
  transporter in `GeometricLie.Correspond` over the separable closure.
