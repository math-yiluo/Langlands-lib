# Twisted trace ratios on a scalar Hecke corner

`SphericalTwistedTraceRatioStatement` uses an admissible local
representation, a Haar measure and the Hecke corner of a compact open
subgroup. Suppose the corner acts on the fixed space by a scalar
character `χ`, as for a spherical fixed line. Let the local group
automorphism preserve the subgroup, and let `A` be a bijective
intertwiner for that automorphism. The twisted trace of any corner
test `f` equals `χ f` times the twisted trace of the corner unit.
The statement leaves the action of `A` on the fixed space arbitrary.

`sphericalTwistedTraceRatio` uses `twistedDistribution_corner` to
compress the two traces to the fixed space. The unit acts by the
identity, and a corner test acts by its scalar. Linearity of the
finite-dimensional trace gives the assertion. This allows a finite
set of factors to grow while the original unit factors retain their
twisted trace contributions.

`integratedAction_eq_smul_of_cornerScalar` evaluates the scalar action
on a fixed vector in the original representation. With an invariant
positive Hermitian form and a nonzero fixed vector,
`sphericalCornerScalarControl` uses `integratedHeckeScalarControl`
to bound `χ f` by the `L¹` norm. When the measure is invariant under
inversion and a second corner test is the adjoint, its scalar is the
complex conjugate of `χ f`.

This is a consequence of the Library's fixed-space trace formula.
It applies to the spherical factors in the restriction of the twisted
spectral sum by Hecke characters in Henniart–Lemaire, *Changement de
base et induction automorphe pour GLₙ en caractéristique non nulle*
(2011), II.6.10, printed p. 126 (PDF p. 134).
