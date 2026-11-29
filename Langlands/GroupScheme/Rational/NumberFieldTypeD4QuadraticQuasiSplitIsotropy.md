# Isotropy of quadratically quasi-split type D4

`numberFieldTypeD4QuadraticQuasiSplitIsotropy` proves
`NumberFieldTypeD4QuadraticQuasiSplitIsotropyStatement`. A locally finite-type
affine simply connected group of type \(D_4\) over a totally complex number
field has positive split rank if it becomes quasi-split over a quadratic
Galois extension. The type is expressed by its actual numbered Tits index.

Intersecting an opposite Borel pair over the quadratic field gives a maximal
torus over the base. On a pinning over the separable closure, the ordinary
Galois action is the star action up to simultaneous negation. A reflection
makes the two star-fixed roots of Cartan type \(A_2\) into a simple face.
Choose a cocharacter whose simple zero roots are precisely that face.
The roots with zero pairing are all fixed by star, and ordinary Galois
conjugation preserves their set. The resulting cocharacter centralizer
descends, with a simply connected derived group.

The roots of the derived group are the restrictions of the ambient zero
roots. The identity between the root pairings, and perfectness of the
pairing for split tori, identify character restriction with the character
map in the actual derived root datum. Naturality and semisimple character
rigidity show that on the derived torus each Galois element acts as the
identity or simultaneous negation. The signed-character splitting theorem
then gives a splitting field of degree at most two for the torus. If the
torus already splits, the supplied quadratic extension can be used.

A pinning over this quadratic splitting field has Cartan type \(A_2\)
by comparison over the separable closure. If the original group were
anisotropic, its closed derived subgroup would also be anisotropic. Its
quadratic hermitian presentation in dimension three is isotropic over the
totally complex base, a contradiction.

This is the geometric and hermitian part of the trialitarian isotropy
argument of Platonov and Rapinchuk, *Algebraic Groups and Number Theory*
(1994), §6.6, Theorem 6.26, printed pp. 353–354. The Lean argument applies
the reflected \(A_2\) face to any actual type \(D_4\) index satisfying the
quadratic quasi-splitting hypothesis.
