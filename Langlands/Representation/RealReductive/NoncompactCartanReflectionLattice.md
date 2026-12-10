# The lattice obstruction for a noncompact imaginary reflection

The half-turn \(\exp(\pi iU)\) of a normalized noncompact imaginary
root plane acts on its Cartan subalgebra by the root reflection.
The proof sets the angle to \(\pi\) in the adjoint rotation formula
and uses the trace-form normalization to identify the resulting
Cartan endomorphism with `rootReflection`.

The zero Levi Lie algebra maps into the full Levi Lie algebra.
The two ambient exponentials of \(iU\) agree under this inclusion.
Thus `noncompactRootRotationInComplexLeviHull` gives the rotation as
an element of the complex hull of the full Levi, including when
\(U\) comes from the identity component of the zero Levi.

`hasReflectionLatticeObstruction_of_corootCoordinates` uses supplied
coordinates \(C\) on the Cartan centralizer in this complex hull.
Write \(S\) for the integral conjugation matrix and \(a\) for the
coordinate vector of the coroot homomorphism. The conjugation law
for this homomorphism gives \(Sa=-a\). The proof evaluates at
\(2\in\mathbb C^\times\), uses injectivity of \(C\) and takes norms
in each coordinate, where distinct integral powers of \(2\) are
distinct. A fixed dual point whose value on \(a\) differs from
one then gives \(a\notin(1-S)\mathbb Z^r\) by `DualTorusLattice`.
The right conjugation cocycle of the half-turn is \(C((-1)^a)\)
by `NoncompactCartanCorootCocharacter`. These identities supply all
the fields of the logarithmic witness in `ReflectionTorusCoordinates`.

This is the rank-one construction underlying the coroot lattice
condition in Shelstad, *Orbital integrals, endoscopic groups and
L-indistinguishability for real groups* (1983), §§2.10 and 3.7,
especially (3.7.5).
