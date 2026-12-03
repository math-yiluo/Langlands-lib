# The nearby stalk at a finite Fourier target

`finiteTargetNearbyStalk` proves `FiniteTargetNearbyStalkStatement`
for the second vertex of the specialization sequence in Laumon (1987),
(2.3.2), pp. 159–160. Every cohomology module of the nearby stalk is
finite over the condensed coefficient section ring. Its rank is the
generic stalk dimension of the adic cohomology sheaf of the input in
the same degree.

On the strict identity chart, nearby cycles are the special-fibre
pullback of the derived direct image from the geometric generic
fibre. Pullback to the special point composes with that restriction.
The identity chart is isomorphic to the strict trait, and the
strictly henselian comparison identifies the derived coefficient
sections at the geometric special point with those of the direct
image on the trait. The direct-image comparison then computes them
on the geometric generic fibre. The latter is the spectrum of the
separable generic closure. `finiteFourierTargetNearbyCoefficientComplexIso`
combines these isomorphisms and the composition of derived pullbacks.

The cohomology of the resulting coefficient complex has the rank of
the geometric stalk of the adic cohomology sheaf. To compare it to
the chosen generic stalk, first extend the field of the point to an
algebraic closure. On the spectrum of the separably closed field the
pulled-back lisse sheaf splits as a finite biproduct of the unit.
The extension preserves this biproduct, so the dimension stays the
same. Both algebraically closed points lie over the generic point,
which belongs to the nonempty lisse open of the cohomology sheaf.
Constancy of the lisse stalk dimension identifies the two dimensions.
