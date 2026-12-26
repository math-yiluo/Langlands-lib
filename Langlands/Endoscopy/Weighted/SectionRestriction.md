# Restriction of two normalizer sections

This step of the relative factor calculation for Mœglin–Waldspurger
I.6.3(13) compares the two normalizer products on the same set of
positive root directions. The ambient group and centralizer may have
different absolute roots and different normalizer groups.

`RootSigns.Restriction` pulls a section as in `SignedSection` back
along a homomorphism of acting groups and maps its values into a
common group. The map is equivariant along the pullback. An index map
from the absolute positive roots to the common positive directions
must preserve the signs of inverse images.

For two steps, the first and total signs determine the second sign
by the signed permutation law. Hence preserving the signs suffices
to preserve the condition of changing sign twice. Grouping the
product by the index map then gives `group_defect`. In particular
the label on an empty fibre is the identity.

`Labels` asks for equality of the image of each fibre product with a
specified torus value. Induction over finite products transfers this
to the full defect inside the possibly noncommutative target.
`Restriction.product` combines this equality with the absolute
section formula. Given `Normalizers.Alignment` and both label
identifications, `Alignment.ofSections` constructs the two word
families with the required laws. In the second identification the
torus map is conjugated by the inverse of the placement element.
