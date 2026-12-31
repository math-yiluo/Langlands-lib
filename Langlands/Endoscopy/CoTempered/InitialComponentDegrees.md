# Assembling signed degrees from the surviving terms

`InitialComponentDegreesStatement` is a derived step in the comparison of
Aubert dual labels motivated by AGIKMS, Lemma 7.2.2 and §7.3
(arXiv:2410.13504v3, pp. 122–129). It isolates the orientation signs in the
homogeneous terms of the complex for an index-two group.

Let the full group of `L` be identified with the product of `G` and the full
group of `H`. The second projection maps the identity subgroup into that of
`H` and the chosen outside involution to the one for `H`. Embed the residual
roots into the larger root set equivariantly for the two involutions. The
embedding need not preserve order.

For an irreducible label, `part` is the normalized induction of the Jacquet
module of its restricted model at a set of removed roots. `move` transports
this term by the outside element before inserting the orientation sign.
Assume the terms for `L` vanish off the embedded subsets. On each embedded
subset assume a linear equivalence from the tensor of a fixed smooth `G`
representation `A` with the corresponding term for `H` to the term for `L`.
It intertwines the identity subgroup actions and commutes with `move`,
including the first coordinate action on `A` in both comparisons.

Then for each natural degree the signed full representation for `L` is
isomorphic to the pullback of the tensor of `A` with the signed degree for
`H`. This gives the degree hypothesis of `InitialComponentTensorStatement`.
No compatibility with the differential is asserted.
