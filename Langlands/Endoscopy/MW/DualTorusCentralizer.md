# Dual torus centralizers in complex matrix coordinates

`Langlands.Endoscopy.MW.DualTorusCentralizerStatement` compares two
centralizers used in the constructions of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.3.3 (3) and
I.3.4, pp. 61–63. It gives geometric sufficient conditions for the
matrix hypotheses of `EllipticExtensionStatement` and
`ReverseLeviStatement`.

Let the ambient dual be the matrix image of a smooth connected affine
complex group \(G\) by a monomorphic representation \(\rho\). For a split
subtorus \(i:T\to G\), put \(A=\rho(i(T(\mathbb C)))\). The centralizer
of \(A\) in the ambient dual is connected in the classical topology. For
any representative \(j:Z\to G\) of the scheme centralizer of \(i\), the
image of \(Z(\mathbb C)\) by \(\rho\circ j\) equals this matrix
centralizer.

* Suppose the dual of a twisted Levi subgroup in the matrix model is the
  image of such a \(Z\), and the first coordinates of the Levi L-group
  and the twist commute with \(A\). Then the Levi is the centralizer in
  the ambient dual of the identity component of its jointly fixed center,
  as required by `DualSubgroup.IsJointLevi`.
* For a `DatumLevi` whose connected fixed center is \(A\), the dual kernel
  of its `reverseGroup` is connected. This supplies the connectedness
  needed to construct the restricted elliptic datum.

The identification of the relevant torus in a given geometric realization
is an input. The comparison itself only uses the ambient representation,
the split subtorus and, for the image equality, the functor of points
property of the centralizer.
