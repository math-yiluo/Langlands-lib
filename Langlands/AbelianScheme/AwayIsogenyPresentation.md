# Prime-to-\(p\) numerator of a localized isogeny

Over a connected locally noetherian base on which the prime-to-\(p\) integers
are invertible, `isPrimeToPIsogeny_of_homToHomP` detects prime-to-\(p\) degree
of an actual homomorphism by its invertibility after localization at \(p\).
`exists_integralInverse_of_homToHomP` clears a positive prime-to-\(p\)
denominator of the inverse. Injectivity of localization on the actual Hom
groups gives the two inverse equations up to multiplication. Geometric
torsion ranks at the chosen algebraically closed
point compute the rank of the multiplication map. The two isogeny degrees
divide that rank, a power of an integer coprime to \(p\).

`primeToPIsogenyPresentationOfAway` first clears a denominator of the original
localized isogeny and applies the criterion to the numerator. The resulting
presentation uses only torsion orders that are invertible on the base.
