# Descent with a prescribed special reference apartment

`referenceApartmentDescent` constructs the fixed-point embedding for the
specified upper valuation class and the coefficient action on its quotient.
It specializes `unramifiedValuationDescent` to the prescribed special torus
and uses `omegaCompatibleApartmentUniqueness` to identify the restricted
class with the supplied lower class. The carrier description, injectivity
and normalizer comparison for restriction give the corresponding hypotheses
for the lower class. The root pullback for the affine lift follows from
`descentAffineMap_roots_of_unramifiedAffineRootRestriction`.

`apartmentDescentData` assembles the equivariant quotient embedding. The
filtration-to-fixer inclusion follows from torus and field restriction. The
upper apartment map is injective, and the fixed-building-point theorem
supplies the range of the quotient embedding.

The image of the affine lift is fixed by equivariance with the apartment
maps and coefficient fixation of the quotient embedding. In the converse
direction, `apartmentGaloisFixed_of_fixed_image` compares the assembled
coefficient action with the action on the valuation quotient. Compatibility
of the valuation quotient with the apartment action and injectivity of the
apartment map then recover fixation of the upper apartment point. It
restricts to a point of the lower class by the carrier description, and
injectivity of restriction recovers the original point under the affine
lift.

The construction uses Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach*, §§9.2.2–9.2.3 and 9.6, and the set form of Proposition 9.4.28.
