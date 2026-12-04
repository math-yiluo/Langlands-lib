# Coefficient sections of nearby cycles on the identity trait

`identityTraitNearbySectionsIso` identifies the derived coefficient
complex of the geometric special stalk of nearby cycles on the identity
chart of the henselian end over a finite field with derived coefficient sections at the
geometric generic point. It applies to any complex on that trait and
any commutative condensed coefficient ring. On the target trait at
infinity, this is the identity-trait identification of the geometric
generic stalk with nearby cohomology. Laumon (1987) uses it in the proof
of Proposition (2.3.3.1)(ii)–(iii), printed p. 161, where the geometric
generic stalk of the transform at infinity is computed from nearby
cycles. Part (iii) states the resulting stationary-phase decomposition.

The identity chart becomes the strict target trait after strict base
change. Its special point is the closed point and its geometric generic
fibre is the spectrum of the separable closure of the generic field.
The proof rewrites the stalk of \(i^*Rj_*\) using
`strictlyHenselianDerivedCoefficientSectionsIso`. Sections at the
closed geometric point become sections on the strict trait.
`rightDerivedLowerStarCompCoefficientSectionsIso` then computes those
sections on the geometric generic fibre. The identity chart and fibre
isomorphisms identify all the pullbacks with the pullback of the
original complex to that point.

`finiteFourierTargetNearbyCoefficientComplexIso` expresses the target using pullback along the composite generic-point map. Here it uses the two successive pullbacks, related by `leftDerivedUpperStarComp`. [Nearby stalk on the identity chart](FourierFiniteNearbyStalk.md)
