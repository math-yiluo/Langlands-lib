# From local constancy to a finite étale cover

This module supplies the descent arguments for the comparison of
Picard kernels in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§4.8.2 and 4.9.1–4.9.3.

For an fppf locally surjective homomorphism \(r:G\to H\), the sieve of
maps to \(H\) admitting a lift to \(G\) covers \(H\). The kernel pair
identifies the pullback along \(G\to H\) with a projection from the
product with \(\ker r\). Pulling this square back along each lift lets
`of_kernel` descend properties local on the target for the fppf topology
and stable under base change. In `finite_etale` the two properties are
finiteness and étaleness. Local surjectivity also implies surjectivity
of the underlying morphism of schemes.

`LocallyConstantPoints` says that points over every parameter become
pullbacks of ground-field points on an fppf cover. Applying it to the
identity of a scheme \(Z\) shows that every morphism to \(Z\) is flat.
Indeed, on a covering sieve it is obtained by base change from a scheme
over the field. Two successive coverings give the same local constancy
for \(Z\times_k Z\).

For an affine group locally of finite type over an algebraically closed
field, the unit is therefore a flat monomorphism locally of finite
presentation, hence an open immersion. The open singleton at the unit
gives finiteness by `isFinite_of_open_singleton`. Applied to the square
of the group, the flatness result makes the diagonal an open immersion.
This gives formal unramifiedness and hence étaleness over the field.
