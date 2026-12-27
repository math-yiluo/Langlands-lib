# The class of a shifted tensor unit

The cap action in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§7.4.6–7.4.9, lowers degree by one on the Tate module. To compare a
class represented by a map from the shifted unit with its action on
ordinary cohomology, one needs to know which class represents the
shifted unit itself. Here the shift $a$ is arbitrary and $a+i=0$.
The degree of interest is $i=-1$.

For a single complex over an abelian category, `CapCycles.single_shift`
identifies the map on cohomology induced by moving a single object from
degree $a+i$ to degree $i$ with the identity in the canonical coordinates.
The proof checks the component on cycles and passes to the quotient by
boundaries. `CapDerived.single_shift` transports this identity through
localization using the compatibility of cohomology with shift maps.

Under the hypotheses on the derived tensor in `CapUnit`, the map
`CapDerived.singleUnit` goes from the single object in degree $i$ on the
unit to the derived unit shifted by $a$. By naturality of the shift
isomorphism, its degree-$i$ class corresponds to the unshifted unit class
(`singleUnit_class`). Consequently the product of this class with
$H^j(A)$, followed by moving the shift out of the tensor and identifying
$H^{i+j}((\mathbf{1}\otimes A)[a])$ with $H^j(\mathbf{1}\otimes A)$,
is the map induced by the inverse left unitor (`product_singleUnit`).
This follows from `product_shift` and `product_unit` with the shift on
the first factor.
