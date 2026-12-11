# The Weyl pairing with an induced character

`ParabolicPair.exists_integral_mul_inducedRegularCharacter_eq` gives the
attaching-Cartan formula for the pairing of a function with a regular character
of normalized induction. It assumes integrability of the pairing and vanishing
of the regular orbital integrals on Cartans of greater split rank.

The proof applies the support clause of `InducedCartanCharacterStatement` to
localize the Weyl integral. On the attaching Cartan, the character value clause
applies to the images of one finite nonempty set of normalizer elements. These
images represent the Levi conjugacy classes at almost every regular point, and
injectivity on the set gives the sum by `Finset.sum_image`. Splitting the absolute
discriminant into two square roots absorbs one factor into the character
formula and leaves the other multiplying the orbital integral. Both Weyl
integrands vanish on the singular set by their discriminant factors.

This is the single-Cartan step in the route to S14.7 in the real reductive
groups design note. The character input is the formula from Knapp (1986),
*Representation Theory of Semisimple Groups*, §X.3, (10.20)–(10.23),
printed pp. 347–349, as stated in `InducedCartanCharacterStatement`. The
normalizer sum uses (10.27) and the discussion of the Levi classes, printed
pp. 352–353.
