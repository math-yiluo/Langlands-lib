# Genuine characters attached to the elliptic weights

Fix a compact Cartan of a connected real group with a frame for a positive
system $P$. For an integral exponent $e$, `Frame.ellipticCharacter` pulls
`torusBase e` back along the unitary coordinates of the frame. This base
character includes the subtraction of the half-sum for $P$. To express it
on the cover for $Q$, divide by the root character for the shift from $P$
to $Q$, then multiply by the tautological cover coordinate. Continuity of
the base character gives genuineness. For $Q=P$ the shift is trivial and
`torusBase_comp` identifies the result with `weightLift`.

For an exponent in `SignedSpectrum`, `torusBase_position` identifies the
pullback with the character of a placement of the orthogonal planes. The
exponential formula `adapt_exp` gives its cover differential as
$\sum_i e_i\,\mathrm{form}_i$. Equality of two such characters implies
that their differentials agree on the image of the Cartan Lie algebra of
the zero group. Compactness makes the split Lie algebra trivial, so the
map onto the Cartan Lie algebra is surjective. If the forms are linearly
independent over the reals, comparing coefficients recovers the exponent.

`EllipticParameter.translate` uses the standard image of a factorization
and `lift_class_iff` to replace the cocycle by a weight cocycle in the same
class. They have the same descended character. Thus some real Weyl translate
of the original character equals `ellipticCharacter` for a signed exponent.
With independent forms that exponent is unique for the chosen translate.
These implications use discrete angular data and a compatible standard
image, without a stability hypothesis.

Conversely, suppose the section is admissible and stable with finite dual
centralizer. From the equality after translation one recovers genuineness
by translating back. The Weyl maps compose in reverse order and the identity
class acts trivially. For the weight cocycle, `exists_ellipticLift` and
`factors_ofWeights_iff` from the elliptic factorization and weight calculations
supply an actual lift and factorization. This proves
`ellipticParameter_iff_translate`. Using the identity translate gives
`ellipticParameter_character` for each allowed exponent, in particular
`ellipticParameter_ordered` for the ordered chamber. The real Weyl element
is chosen independently of the signed placement used to select an exponent. The
construction does not identify a representation or assert its character
formula.
