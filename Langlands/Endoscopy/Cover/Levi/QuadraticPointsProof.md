# The continuous splitting of the signed quadratic Levi cover

`QuadraticLevi.localCovers` proves [the local comparison and examples](QuadraticPoints.md).
The inclusion is [a twisted Levi](QuadraticProof.md) and the torus does
not split over the base. The **central extension of its points splits**.
The reason is that the two [root labels](QuadraticRootsProof.md) are
*twice* a character and its negative. The two possible choices of orbit
representative give reciprocal coordinates in the lift.

## Evaluation on the actual points

In `primitive_value`, put $E=F[\omega]$ with $\omega^2=d$.
First evaluate the character of $\operatorname{Res}_{E/F}\mathbf G_m$
corresponding to the exponent function supported at the identity embedding,
with value one there. The base change formula for character evaluation
and `WeilGm.rationalCharacterEval_extend_eq_prod` give a product over
embeddings. Only the identity contributes, so the product is the original
unit. Transporting from rational to affine points gives the unit obtained
by applying $E\otimes_F F\simeq E$. On a norm-one point the tensor is
$1\otimes x+\omega\otimes y$ by `EllipticSL2.affineTensor_expand`.
The tensor isomorphism sends this to $z=x+y\omega$. Evaluation commutes
with precomposition by the inclusion of the norm kernel by functoriality
of rational base change. Thus the restricted character evaluates to $z$.

The primitive character has integer coordinate one. `positive_exists` and
`root_value` apply the root calculation in this coordinate, giving exactly
$z^2$ and $z^{-2}$. For a root $r$ write $u_r=z$ in the first case and
$u_r=z^{-1}$ in the second. Nonidentity automorphisms interchange opposite
roots, so the stabilizer of $r$ is trivial. The automorphism $\sigma$ chosen
by `orbitMap` exchanges the roots and is therefore nonidentity. Rationality
of the point and negation of the primitive character give $\sigma z=z^{-1}$.
Consequently `orbit_square` verifies both membership in the required field
units and the equation
$$
  u_r / \sigma(u_r) = u_r^2 = r(t).
$$

## Topology and the section

`coordinate_homeomorph` compares the two topologies via the same matrix.
The closed immersion into $\mathrm{SL}_2$ embeds affine points, and the
special linear point homeomorphism identifies this map with the matrix
embedding defining the topology of `Torus d`. The coordinate equivalence
is therefore a surjective embedding. In `signedLift` the external sign is
one and each orbit coordinate is $u_r$ for the representative `O.out`.
Multiplication and continuity follow coordinatewise from the preceding
homeomorphism, continuity of the unit coordinate, and inversion.
Passing to the quotient yields `torusSection`, with projection the identity.

`is_double_cover` extends the absolute value of the complete base field to
$E$. Its norm topology equals the module topology by finite dimensionality.
The [general double cover theorem](../DoubleCoverProof.md) then supplies
exactness and the topological properties for the given datum.

The derived subgroup of a commutative torus is trivial, so the identity
is its fppf abelianization. An inclusion of a larger torus through which
the identity factors would be a monomorphism with a right inverse, hence
an isomorphism. Thus the identity is also a maximal torus, and the map to
the abelianization is the identity. The point pullback is the graph of
the projection $p$. Its continuous inverse to first projection is
$x\mapsto(x,p(x))$, which also identifies the sign maps. Transport of
`torusSection` along this inverse gives the Levi section.

## Comparison with the quadratic model

`local_classes` proves that the norm subgroup has index two and applies
`EllipticSL2.localClasses_of_index`. In the ultrametric case the norm
valuation gives the nonarchimedean local field structure and the quadratic
norm index theorem applies. Otherwise the archimedean classification of
Henselian valued fields gives an algebraically closed or a real closed
field. Nonsquareness excludes the first case. In the second, the embedding
with real image orders the field. Then $d<0$, and nonzero norms
$x^2-dy^2$ are positive. Every positive element is a square, hence already
the norm of a scalar.

In `section_coordinates`, exactness shows that each element of the signed
cover has a unique expression $s(t)i(a)$, with $s$ the torus section and
$i$ the sign inclusion. The map from `Torus d` times the two signs to the
cover given by this expression is a continuous homomorphism and a bijection.
Its source is compact and its target Hausdorff, so it has continuous inverse.
`compare_root` composes the resulting coordinates with the inverse of
[`EndoscopicSL2.splitCoordinates`](../SL2Proof.md). The formulas for the
projection, sign and section in those coordinates identify the section with
`EllipticSL2.rootSection`, namely $z\mapsto(z,[z])$ in the squaring pullback.
This compares the signed root cover with the explicit root model only.

Finally `local_example` combines the comparison with the geometric theorem.
Over the reals, $-1$ is nonsquare and evaluating `realTorusCircle` at the
unique coordinate gives the circle. Over $\mathbf Q_p$ the valuation of
$p$ is one, whereas the valuation of a square is even. This works also
for $p=2$.
