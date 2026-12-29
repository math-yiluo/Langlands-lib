# Proof of comparison for a dual torus centralizer

`Langlands.Endoscopy.MW.dualTorusCentralizer` proves
`DualTorusCentralizerStatement`. The argument passes between the scheme
and the classical topology through the same matrix representation.

## Detection on complex points

Write \(A=\rho(i(T(\mathbb C)))\). A complex point \(x\) of the scheme
centralizer commutes with all points of the torus, so applying \(\rho\)
puts \(\rho(x)\) in the matrix centralizer of \(A\). Conversely,
monomorphy makes the representation injective on points. Matrix
commutation thus gives agreement of \(i\) and its conjugate by \(x\) at
every complex point. Smoothness makes the torus reduced. It is locally
of finite type, and the ambient affine group is separated. Consequently
`hom_ext_rationalPoints` over the algebraically closed field gives equality
of the morphisms. By `mem_torusCentralizer_base_iff` this says exactly that
\(x\) belongs to the scheme centralizer.

Applying the representing property on the base test scheme now identifies
the range of the restricted representation with the matrix centralizer in
the ambient image. Take a smooth closed representative of the torus
centralizer. It is affine and `IsSplitTorus.connectedSpace_centralizer`
gives its connectedness. The classical connectedness theorem
`isConnected_range_rationalMatrix` applied to the restricted representation
then gives the asserted connectedness in the matrix topology.

## The two Levi constructions

For the forward criterion, the torus lies in its own centralizer, hence in
the Levi dual. The commutation hypotheses place it in the jointly fixed
center. Applied to the torus itself, the classical connectedness theorem
puts its image in the identity component of that center. The centralizer
of the component is therefore contained in the centralizer of the torus,
which is the Levi dual. Conversely every element of the Levi dual
commutes with that component by centrality. This proves `IsJointLevi`.

In the reverse construction the kernel of the projection to the Weil
group is the ambient dual centralizer of the connected fixed center.
Replacing this center by the image of the given torus identifies the
kernel with the connected set already obtained.
