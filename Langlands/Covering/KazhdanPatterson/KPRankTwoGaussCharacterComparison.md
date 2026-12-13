# Character inputs for the Gauss continuation

`nonempty_gaussContinuedFamilies` constructs the complex factors for the
comparison of Kazhdan and Patterson, *Metaplectic forms*, §II.3, p. 134.
At each infinite place the restriction of the inducing character determines
angular weights and complex exponents. The negative adelic phase, including
the rational multiplier, is a scaled complex character. For this character
and the Haar measure given by complex volume, the compact-finite Jacquet
nonvanishing theorem gives a flat family with entire continued value
nonzero at the original exponents. The open-cell identity identifies this
value on the dominant region with the required integral. Choosing these
data independently at every infinite place yields the family.

`gaussWhittakerScaling` applies the change of character for rank two. The
projection kernel of the arithmetic cover is central and killed by the
cover degree. Evaluating at the identity therefore replaces scaling the
character by evaluation at the rational diagonal lift.
