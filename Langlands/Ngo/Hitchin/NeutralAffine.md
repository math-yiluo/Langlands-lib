# The neutral subgroup on a curve

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.10,
pp. 71–72, uses extension of structure group from \(J_a^0\) to \(J_a\)
and the induced homomorphism on Picard components. The regular semisimple
locus gives a nonempty open on which \(J_a\) has connected fibres.
The following affineness argument supplies a hypothesis of the construction
`picardComponentsMap` for this situation.

## An open immersion over a curve

Let \(p:Y\to X\) be a morphism to an irreducible topologically noetherian
scheme of dimension at most one. Suppose an open immersion \(j:Z\to Y\)
contains the inverse image of some nonempty open \(U\) of \(X\), and
its image intersects each closed fibre in a closed subset of \(Y\).
Then `affineOpen_of_closedFibers` proves that \(j\) is affine.

At a point of the image, take an affine neighbourhood in the image.
For a point \(y\) outside it, take an affine neighbourhood \(A\) of
\(p(y)\) and a principal open \(D(r)\) in \(A\) containing the generic
point of \(X\) and contained in \(U\). The complement in \(X\) consists
of finitely many closed points. Delete from \(Y\) the intersections of
the image with their fibres. This removes a closed set missing \(y\).
Take an affine neighbourhood \(V\) of \(y\) in the remainder over \(A\).
On \(V\) the image is precisely the principal open of the restriction
of \(p^*r\). Its inverse image under the open immersion is affine.

## Application to Picard components

For a relative identity component, the fibre comparison in
`Langlands.GroupScheme.RelativeIdentityComponentFiberComparison` gives
closedness on closed fibres and identifies the inverse image on each
residue fibre with its identity component. A connected fibre thus lies
entirely in the image. Composing the affine inclusion with the affine
structure map gives `relativeIdentityComponent_affine`.

`NeutralInclusion` records the dimension bound, the relative identity
component property and connectedness of the ambient residue fibres over
a nonempty open. For commutative groups on such an irreducible noetherian
curve over a field, with smooth affine ambient group, the subgroup is
also smooth by openness. `NeutralInclusion.componentMap` therefore applies
`picardComponentsMap`. Its formula `componentMap_class` sends the class
of a torsor to that of any extension along the inclusion. Surjectivity
and finiteness of the kernel in Lemma 4.10.2 are separate assertions.
