# Descent of the comparison of Levi preimages

`LeviPreimage.compareGeometric` supplies a rational comparison for the
inverse images of a common Levi in the simply connected derived covers
used in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§4.4 and §5.4, pp. 153–155. This is a consequence of the uniqueness of
lifts and Galois descent.

Consider two squares as in `LeviPreimage` over a field $k$. Suppose the
ambient vertical arrows are the composites of simply connected covers
with the inclusions of the derived groups. Assume the first inverse image
is connected reductive and the second is affine. `Aligned K i i'` means
that an isomorphism over the field extension $K/k$ carries the embedding
$i$ to the embedding $i'$ of the same group. This condition passes to
any further restriction by precomposition. If $K/k$ is Galois, there is
a unique isomorphism of the inverse images over $k$ commuting with their
projections to the common group.

The proof first extends both squares to $K$, lifts the ambient
isomorphism to the derived covers and applies `compareOver`. For the
uniqueness step, `cancel` composes with the inclusion of the inverse
image. Equality downstairs implies equality after projection to the
derived group, since the derived inclusion is a monomorphism. A central
isogeny admits at most one lift from a connected reductive source. This
proves equality upstairs and hence in the inverse image.

For each Galois automorphism the two composites with the canonical
descent isomorphisms have the same projection by naturality. Their
source is isomorphic to the base change of the first inverse image,
so `cancel` proves Galois compatibility. `Descent.GaloisHom.iso`
descends the comparison. Faithful flatness of the extension detects
the desired equality of projections, and `cancel` gives uniqueness
over the ground field.
