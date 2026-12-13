# Minimal parabolic pairs under a compact Cartan cover

For the minimal parabolic data of Wallach (1988), §2.2.1–2.2.7, printed
pp. 48–51, the split subspace and regular element are enough to transport
the pair. This comparison is used to carry the growth condition of
`BlattnerModel` through a cover.

First, `complexLieEquiv_cartan` shows that the complexified differential
commutes with the complex-linear Cartan involutions. The joint root spaces
for the compact Cartan, including the zero weight space, span the Lie algebra.
On each nonzero root vector the involution acts by a sign, positive exactly
for vectors of the compact algebra. The differential carries the root spaces
and compact algebra to their counterparts, so these signs agree. Taking real
coefficients on pure tensors gives `lieEquiv_cartan`. This identifies the
subspaces of dagger-fixed vectors, and preservation of brackets identifies
commuting pairs.

`liftSpace` takes the inverse image of an ambient subspace in the Lie algebra
and embeds it in the ambient algebra upstairs. `spaceEquiv` restricts the
differential to corresponding Lie subspaces. `liftMinimal` uses the lifted
split subspace and the inverse image of the regular element. Maximality among
commuting dagger-fixed subspaces transfers by the preceding comparisons. This
implies the required centralizer condition, and the centralizer of the lifted
regular element centralizes the whole lifted subspace by the same bracket
comparison. `splitEquiv` identifies the two split components and carries the
regular element upstairs to the one downstairs.
