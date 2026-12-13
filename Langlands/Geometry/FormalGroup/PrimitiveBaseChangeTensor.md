# Extension of primitive covectors to the tensor product bialgebra

Let \(k\to K\) be an extension of perfect fields of characteristic \(p\),
with \(p\) prime, and let \(A\) be a commutative \(k\)-bialgebra, all in one
universe. Write \(P_k(A)\) for `DieudonneCovectors.primitives p k A`, the
Witt submodule of full covectors whose coproduct equals the sum of their
two images under the factor inclusions. The map `primitiveTensorMap` is
\[
 P_k(A)\longrightarrow P_K(K\otimes_k A),\qquad
 (x_{-i})_{i\geq 0}\longmapsto (1\otimes x_{-i})_{i\geq 0}.
\]
It is semilinear over \(W(k)\to W(K)\), with the coordinate formula
`primitiveTensorMap_coeff`. The construction is motivated by the affine
base change formula of Fontaine, *Groupes p-divisibles sur les corps locaux*,
Chapter III, no. 2.2, pp. 134–135, preceding Proposition 2.2 and in part (i).
Here the map is derived directly for arbitrary extensions of perfect fields.

The lemma `mem_primitives_tensor_iff` tests primitivity on the extended
bialgebra by applying the three original maps tensored with \(K\). To prove
this, apply the injective covector map of
`FiniteBialgebraHom.tensorSquareEquiv` to the defining equality. The tensor
square comparison intertwines comultiplication, and its pure tensor formula
identifies the two inclusions. Now applying the covector map of
\(A\otimes_k A\to K\otimes_k(A\otimes_k A)\) to the original equality proves
that the displayed map preserves primitivity.

For semilinearity, `full_smul_scalarTower` compares the two scalar actions
on full covectors in any compatible \(K\)-algebra of characteristic \(p\).
Fix an output coordinate and take a window long enough for both scalar
products to stabilize there. The Witt map commutes with inverse Frobenius
by injectivity of Frobenius over \(K\) and the coordinate formula for
Frobenius in characteristic \(p\). Hence the inverse twists of the scalar
give identical Witt vectors in the algebra. Multiplication in that window
gives the same coordinate, which proves compatibility. This converts the
\(W(k)\)-linearity of the covector map of the inclusion to semilinearity.
