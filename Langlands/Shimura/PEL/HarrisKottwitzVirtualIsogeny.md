# Rational polarized isogenies of virtual objects

`VirtualDatum.Isogenous` relates two virtual Harris objects over the
same residue closure, of the same period, by an isomorphism in the rational
category of abelian schemes. It must intertwine the algebra actions and
virtual Frobenii and pull the polarization back to a nonzero rational
multiple of the source polarization. This is the equivalence used to group
fixed points in Kottwitz, *Points on some Shimura varieties over finite
fields*, §§16–17. The relation ignores integral lattices and levels.

`VirtualDatum.MarkedBy` allows a general rational form on the target,
so the same relation handles the change of form in
`VirtualReference.ChangedBy`. Composition and inversion preserve the
intertwining identities by associativity and cancellation. Pullback along
a composite multiplies the similitude factors, and pullback along the
inverse inverts the factor. Thus two markings with the same target form
give an isogeny by composing the first with the inverse of the second.
This also gives symmetry of `Isogenous`, and its equivalence relation is
bundled as `VirtualDatum.isogenySetoid`.

`VirtualReference.ChangedBy.iff_isogenous` fixes one realization of a
rational change. A second object realizes the same change exactly when
it is isogenous to the fixed realization. The converse follows by
precomposing the given marking. This result presupposes a realization.
