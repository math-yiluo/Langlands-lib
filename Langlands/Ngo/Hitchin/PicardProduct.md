# Addition on Picard components

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.3.1 (p. 58),
uses the Picard groupoid of torsors under the regular centralizer. The
component group occurs in §4.10 (pp. 71–72). Here we construct the group
law on the connected-family quotient of `PicardComponents` directly
from that groupoid law. The construction works for any scheme $X$ over
a field and any commutative group scheme $H$ over $X$ with affine, flat,
locally finitely presented structure morphism. Comparison with the
topological components of an algebraic stack is a separate assertion.

## Descent of addition

For affine $H$, `picardProduct` chooses a contracted product of two
left torsors using `FppfTorsor.twistedTorsorStatement`. The module
`Langlands.GroupScheme.TorsorProductPullback` supplies two operations.
`ContractedProduct.changeGroup` transports the product along a group
isomorphism by the formula for the transported action.
`ContractedProduct.pullback` uses the pullback adjunction to evaluate
a representative over a test scheme. The two equivariance identities
then follow from the original ones, and the product comparison preserves
the invertible pair map. These constructions give `picardFiberProduct`,
including the identification of the group over the fibre with $H$.

Fix a torsor $R$. For a family $P$ over a connected parameter scheme,
take its product with the constant family of value $R$. At every rational
parameter the constant family restricts canonically to $R$. Thus the two
sums at any two parameters are represented by fibres of one product
family. Product functoriality takes care of isomorphic representatives,
and symmetry gives the same result in the second argument. This proves
the two compatibility properties needed for `Quot.lift₂`.
`picardClass_product` identifies the sum with the class of **any**
contracted product by applying functoriality to the identity maps.
The associator and the symmetry descend to the two corresponding laws.

## Zero and inverses

Flatness and local finite presentation supply the trivial torsor. Its
unit section identifies the left product with the second factor.
For a torsor $P$, `oppositeTorsor` uses the same scheme with action
$h\cdot_{\mathrm{op}}p=h^{-1}\cdot p$. Simple transitivity follows by
inverting the unique translating element. The element carrying $p$ to
$q$ is natural in the test scheme and equivariant in each variable for
the opposite and original actions, respectively. Hence it induces an
isomorphism $P^{\mathrm{op}}\otimes^H P\simeq H$. This gives an inverse
for every class. `picardComponentsGroup` packages the additive commutative
group, and `picardClass_opposite` identifies negation on representatives.
