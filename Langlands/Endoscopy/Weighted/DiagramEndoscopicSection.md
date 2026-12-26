# The normalizer section on the endoscopic dual group

The endoscopic normalizer word in the sign calculation for
Mœglin–Waldspurger I.6.3(13) uses quotient characters as coroots of
the dual group. Assume a based twist and the endoscopic root description
`EndoscopicRoots` on the quotient lattice.

`endoscopicLift` takes the orbit sum in the original root lattice,
multiplied by `innerPower` at the dual value. `endoscopicLift_apply`
uses the endoscopic character formula and `norm_pair` to show that this
is the pullback of the quotient character on every ambient cocharacter.
The perfect pairing implies uniqueness inside the root lattice.

For an injective indexing, `endoscopic_labels` computes the inner sign
for the restricted section. Assume compatibility of actions, chambers,
normalizer maps and multipliability, transport of the absolute labels by
an additive evaluation of the pullback, and agreement of the orbit sum
with the common coordinate at $-1$. The projection is injective and its
image is known from `endoscopic_occurs`, so an empty fibre has exponent
zero. On a singleton fibre, the lift formula and additivity turn the
transported label into the required power of the common coordinate.
