# Apartment cocharacters and Levi containment

The face terms in Waldspurger, *Endoscopie et changement de caractéristique.
Intégrales orbitales pondérées*, §§4.7(5) and 5.3, use a parabolic with a
chosen Levi containing the original Levi \(M\). Here the original Levi
is given by a restriction of the ambient chart. The construction derives
the required containment and geometric root data from a rational
cocharacter in the chart apartment.

For `hj` a chart restriction with embedding \(j\), and `h` the apartment
condition for a cocharacter \(\nu\) with pairing \(w\),
`hj.apartmentLift h` is the cocharacter of the smaller group obtained by
factoring \(\nu\) through \(j\). To see that it exists, take a rational
point of the multiplicative group and extend to the separable closure.
Its image under \(\nu\) is a torus point, and the chart restriction
lifts that point. This puts the image of the original rational point
in the underlying closed image of \(j\). The spectrum of the ground
field is reduced, so the rational point factors through the closed
immersion. Rational points detect this factorization on the split torus
over the infinite ground field. `Restricts.apartmentLift_comp` recovers
\(\nu\), and cancellation of the monomorphism gives `Restricts.inApartment_lift`
with the same \(w\).

If \(w\) vanishes on the smaller root system, all nonzero rational
weight spaces in its Lie algebra vanish. Indeed, `InApartment.weight_support`
forces all coordinates of their scalar extensions to vanish. The weight
decomposition and `dynamicLie` then give the entire Lie algebra in the
centralizer. The full Lie criterion for the conjugation action on a
smooth connected group gives the full centralizer. Taking the inverse
image under \(j\) proves `Restricts.le_centralizer` on all test schemes.

`Inherited.RootParabolic.exists_of_inApartment` uses this containment
together with the geometric support tests of `FacetGeometricWeights`.
It produces a parabolic and Levi representing the dynamic parabolic
and centralizer of the given \(\nu\) when their prescribed root sets
are respectively the nonnegative and zero roots of \(w\) and the latter
contain the roots of \(M\). The existence of \(\nu\) with these signs
is an input.
