# Local regularity of principal tensor images

The argument for Lemma 8.1 in Arthur, *A stable trace formula III*, §8,
pp. 118 and 122–123, uses a common regular locus to compare a rational
point at several places. `TorusCoordinateRegularityStatement` isolates a
fact behind this use of regularity. It concerns a finite family of integral
linear forms on a Galois module $D$ and the corresponding multiplicative
characters in the invariant tensor description of points. No condition on
the rank or freeness of $D$ enters this statement.

For a rational invariant tensor $a$ in $E^\times\otimes D$,
`rationalRegular` means that contraction by each designated form gives an
element of $E^\times$ distinct from one.
There is no integrality condition on that element. In the product of all
character values at infinity and at a finite set $W$ of finite places,
`regularComponents` requires each designated character to be different
from one at **every** such place.

The latter set is open. For any `FullPlace` and any additive identification
of the local invariant tensors with the group of points, the principal
image of $a$ projects to a regular point at that place if and only if $a$
is rationally regular. In that case its `coordinates` belong to
`regularComponents`. Indeed, contraction commutes with diagonal embedding
and projection, and every completion map embeds $E^\times$ injectively.
The regularity condition here models a finite family of character tests.
The statement does not specify which characters arise from a reductive group.
