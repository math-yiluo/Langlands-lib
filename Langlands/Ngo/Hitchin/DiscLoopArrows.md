# Arrows in discrete local coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.15, pp. 84–85,
uses a product of local fibres with a global Picard factor, modulo local
Picard translation. This module derives a categorical calculation for that
construction from `DiscAction`. It applies when both local categories have
been identified with discrete categories.

Fix the gluing equivalence `e`, the equivalence `d` with framed objects,
and the framed action `B` of `DiscAction`. Assume the two categories of
restrictions to the open are groupoids. Let `ℓ` identify the local translating
objects with the discrete labels $I$, and `m` identify the local pair objects
with the discrete labels $J$. Suppose `sm` describes the action on the labels
of all objects. For $i\in I$, write $g(i)$ for the gluing of the object
given by the inverse of `ℓ` at $i$.

For $x,y\in J$ and a global difference object $R$,
`FramedAction.discreteArrowsEquiv` identifies

$$\coprod_{i\in I,\;\mathrm{sm}(i,x)=y}\operatorname{Iso}(g(i),R)$$

with the quotient by `Representative.changes` for the inverse images of
$x,y$ under `m`. Thus the global isomorphism is still part of an arrow.

The counits and the compatibility with `sm` give an equality of labels,
which lifts by fullness of `m` to the required local arrow. A change of
representative forces equal translating labels. After this identification,
faithfulness of `ℓ` forces the change to be the identity, so the global
isomorphisms agree. Conversely, replace the translating object of an
arbitrary representative by the inverse image of its label. The inverse unit
of `ℓ` transports its gluing comparison. The local arrow condition for this
change follows from faithfulness of `m` and uniqueness of arrows in a
discrete category.
