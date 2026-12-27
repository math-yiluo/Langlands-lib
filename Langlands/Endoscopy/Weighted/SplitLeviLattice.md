# Integral split coordinates of the Levi

Let `C : LocalLevi π ρ S` and `A : C.ToralModel`. Thus `A.levi` is a
reductive model of the Levi embedded as a closed subgroup of the ambient
integral model. The pinned torus extends to a relative torus mapping into
`A.levi`. Write $K$ for the separable closure of the local field and $O$
for the valuation ring of $K$. The model `A.splitModel` is the base change
of `A.levi` to $O$ with generic fibre over $K$.

The following properties provide the Lie lattice calculations used for the
unit-discriminant argument of Halleck-Dubé, Lemma 16.17(1), pp. 155–156.

* `A.exists_splitTorus` realizes the pinned inclusion in split coordinates
  as the generic fibre of a closed fibrewise maximal torus of `A.splitModel`.
  Generic maximality and reductivity give closedness and fibrewise
  maximality over the original valuation ring. Both persist under base
  change. Henselian splitting over $O$ supplies a split torus isomorphism,
  and compatibility of the model homomorphism identifies its generic fibre.
* Under `C.Integral`, `A.primitive` shows that a multiple of a pinned simple
  root vector lies in the Lie lattice of `A.splitModel` exactly when the
  scalar belongs to $O$. The closed embedding of the Levi gives the lattice
  by inverse image. Naturality of tangent base change then reduces the claim
  to primitivity in the ambient geometric lattice.
* `A.toral_mem` puts the image of a toral tangent vector in the Lie lattice
  whenever every character value of its toral parameter has nonnegative
  valuation. In split coordinates each component is the derivative of a
  coordinate character. Surjectivity of the character identification in
  `C.L` therefore gives an integral lift of every component. The differential
  of the integral torus map sends the resulting vector to the required one.

The last two arguments adapt the geometric lattice and split torus
calculations of `FacetHyperspecialSplit` and `FacetHyperspecialToral` to the
Levi itself.
