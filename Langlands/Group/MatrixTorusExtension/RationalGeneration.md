# The connected algebraic part of a subgroup of rational points

Let $G$ be a smooth affine group over an algebraically closed field $k$.
Given an abstract subgroup $S$ of $G(k)$, we want to capture all the connected
algebraic families of group elements that lie in $S$. The application is to
the graph of a homomorphism on points whose restriction to a maximal torus
is algebraic. The following argument derives the needed rational point
statements from algebraic image generation and dimension comparison.

* `two_factors` treats a connected $G$ and a dominant map from an affine
  scheme of finite type. Its image contains a nonempty open set because the
  target is irreducible and the image is constructible. Each $g$ in $G(k)$
  is the product of two points in this open set, by intersecting it with
  a translate of its inverse. Both points lift to rational points of the
  domain since $k$ is algebraically closed.
* `generated_points` considers a generated subgroup for which an ordered
  product of a fixed number of copies of the family is dominant. Apply
  `two_factors` to this product in the smooth connected generated group.
  If the family takes its rational points into $S$, both words lie in $S$,
  so the entire generated group maps into $S$ on rational points.
* `max_dimension` selects a smooth connected affine closed subgroup $H$
  mapping into $S$ on rational points, of greatest possible Lie dimension.
  The trivial subgroup gives one example. The injective tangent map bounds
  every such dimension by the Lie dimension of $G$. This selection works
  over an arbitrary field.
* `connected_part` shows that $H(k)$ contains the image of every homomorphism
  from a smooth connected affine group $L$ whose rational image lies in $S$.
  Apply `ImageGeneration.pointedImageGeneration` to the product family from
  $H \times L$, pointed at the pair of identities. By `generated_points` the
  resulting group still maps into $S$ on points. Setting the second variable
  equal to the identity gives a closed inclusion of $H$ into this group.
  A proper inclusion would strictly increase the Lie dimension, so the
  inclusion is an isomorphism. Setting the first variable equal to the
  identity now gives the asserted lifts of points of $L$ to $H$.
