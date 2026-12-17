# Transport of Picard components along a curve isomorphism

`picardComponentsIso` proves `PicardComponentsIsoStatement`. Given an
isomorphism $b\colon X\simeq Y$ over a field $K$ and an isomorphism
$i\colon b^*H\simeq G$ of group schemes on $X$, the equivalence sends
$[P]$ to $[(b^*P).\mathrm{changeGroup}(i)]$. The new action uses $i^{-1}$.
This identifies the component sets defined by connected families on any
such $K$-schemes. Affineness of both groups over their bases enters only
in the assertion about addition.

The motivation is the use of Picard components on the pointed base in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.5, pp. 98–99,
and the finiteness criterion as the marking varies in §6.1, p. 104.
The invariance under changing the presentation of a fibre follows here
from the quotient in `PicardComponents`.

## Compatibility with restriction to a fibre

First allow any $K$-morphism $b\colon X\to Y$ equipped with $i$.
For a parameter scheme $S$, write $p\colon S\times_K X\to X$ and
$q\colon S\times_K Y\to Y$ for the projections and $a=1_S\times b$.
The identity $q\circ a=b\circ p$ gives an isomorphism

$$
 a^*q^*H \simeq p^*b^*H \xrightarrow{p^*i} p^*G.
$$

`across` constructs this isomorphism. `pullFamily` uses it to transport
the action on the pullback along $a$ of a family of $H$-torsors.

A rational parameter gives sections $s$ of $p$ and $t$ of $q$ with
$a\circ s=t\circ b$. Both routes for restricting and transporting the
family therefore pull back along the same map $X\to S\times_K Y$.
`transportComp` compares two successive transports with a single one
by commuting change of group past pullback, combining changes of group,
and applying `FppfTorsor.pullbackComparison`.

To match the group identifications, `project` records the underlying
map $G\to H$ obtained from $i^{-1}$ and the projection $b^*H\to H$.
This map determines $i$ by the pullback property, and `project_composite`
shows that these maps compose. In `section_composite`, the two resulting
maps $G\to q^*H$ agree over $S\times_K Y$ and both project to the same
map $G\to H$, since restriction along a section cancels the projection.
The pullback property gives equality. Applying `transportComp` on each
route now gives the torsor isomorphism `fiberHom`.

## Passing to components

`onComponents` descends the formula on torsors by `Quot.lift`.
Isomorphisms pull back and remain equivariant after changing group.
For the other generator of `PicardStep`, `fiberHom` identifies the two
transported fibres with fibres of `pullFamily` at the same two points
of the same connected scheme $S$. Thus `picardClass_family` identifies
their classes.

For invertible $b$, `exists_leftInverse` pulls back $i^{-1}$ along
$b^{-1}$ and uses $(b^{-1})^*b^*H\simeq H$. With this identification,
`transportComp` reduces the round trip to pullback along the identity,
which `FppfTorsor.pullbackId` identifies with the original torsor.
Thus the reverse map $R$ is a left inverse of the forward map $F$.
Applying the same construction to the reverse data proves $R$ injective.
Cancelling $R$ in $R(F(R(x)))=R(x)$ gives the other inverse law.

Finally, for affine groups, choose representatives of the two classes
and a contracted product using `picardProduct`. `ContractedProduct.pullback`
and `ContractedProduct.changeGroup` give a contracted product of the
transported representatives. Applying `picardClass_product` on both sides
proves preservation of addition.
