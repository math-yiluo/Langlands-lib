# Descent of characters to the compact Cartan

The supplied `CompactCentreDerivedProduct` and `CartanData` give a
covering of the full compact Cartan by the derived compact Cartan and
the connected central torus.
The map `CartanData.centralProjection` gives the central Lie summand
complementary to the inclusion of the derived Cartan Lie algebra.
`CartanData.extendCartanForm` combines forms on the two summands.

If two continuous characters agree on the overlap, their product is
trivial on the kernel of compact Cartan multiplication. The proof of
`exists_cartanCharacter_of_agreement` descends the product along the
surjective homomorphism, and uses the quotient topology to establish
continuity. For the differential, an exponential in the full Cartan is
the product of the exponentials of its two commuting Lie summands.
Evaluating the descended character on this product adds the two factor
differentials. Borel–Wallach (2000), proof of II.5.4, printed p. 41,
uses the ambient central product to factor off a one-dimensional
torus representation. The Cartan descent and differential formula here
follow from the restricted quotient map and the commuting exponential
identity.
