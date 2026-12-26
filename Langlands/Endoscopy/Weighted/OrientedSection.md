# Restricting sections via a projection of oriented roots

For the normalizer calculation in Mœglin–Waldspurger I.6.3(13), the
absolute roots and the common directions can carry actions of different
groups. `RootOrientation.Projection` takes a map of the root sets,
equivariant for the homomorphism from the common group to the absolute
group. The positive half upstairs must be the inverse image of the
positive half downstairs.

The map restricts to `positiveIndex` on the two positive halves.
Applying equivariance to an inverse group element shows that the
inversion signs agree. Given a section, an equivariant homomorphism
of the normalizers and agreement of the pulled words, `restriction`
therefore gives the data of `RootSigns.Restriction`.

For a positive direction all roots above it are positive. Forgetting
the positive subtype thus gives a bijection of the two indexing sets in
`prod_positiveIndex`. Substitution in the label identity gives
`labels_iff`, allowing the product to be taken over all absolute roots
with the specified image. The calculation also allows an empty fibre.
