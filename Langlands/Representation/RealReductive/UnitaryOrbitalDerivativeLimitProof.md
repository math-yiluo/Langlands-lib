# Harish-Chandra's orbital derivative limit on the unitary compact Cartan

`unitaryOrbitalDerivativeLimit` proves
`UnitaryOrbitalDerivativeLimitStatement` for every finite index type with
decidable equality, rank, and signature parameter. The theorem gives the
smooth Vandermonde-normalized orbital integral on the regular angles,
the nonzero collision derivative of the Vandermonde at the reference
angle, and the limit of the collision derivative through all regular
angles.

The proof applies `unitaryOrbitalDerivativeLimit_of_blockLieOrbitalIdentityLimit`.
Near the reference angle, exponential descent rewrites the regular
group integral in terms of a smooth compactly supported test on the
product of the eigenvalue block Lie algebras. The test at zero is the
reference orbital integral. Reindexing the angles identifies the
collision directions with the block root directions. The smooth
exponential multiplier converts the linear Vandermonde back to the
group Vandermonde. The reduction uses the lower derivative bounds and
the Weyl invariance of the multiplier to control the product rule terms
at the collision.

`unitaryBlockTraceOrbital_identityLimit` supplies those bounds and
the full derivative limit at trace scale one. It localizes Fourier
inversion to the support of the descended test and uses uniform
polynomial bounds on the orbital jets of the localized plane waves.
For each frequency the collision derivative factors into singleton
derivatives. The singleton identity limit computes its value in a
sign-aligned chamber and compares the limits across adjacent chamber
walls. Schwartz decay permits dominated convergence for the Fourier
integral.

The descended Haar measure equals \(c\) times the trace-normalized
product by `eq_smul_unitaryBlockTraceHaar_of_density`. At regular
angles the weighted integral is smooth, so every iterated derivative
scales by the same \(c\). This carries the bounds and the limit to the
desired measure. By `unitaryBlockTraceCollisionMass_eq_weyl` the
trace-one coefficient is the signed Weyl ratio times the block
denominator pairing and definite trace mass. The factor \(c\) changes
that mass to the total mass of the definite centralizer Haar measure.
The group reduction divides by the regular torus mass, giving the
compact quotient volume in the statement.

The source of the limit is Harish-Chandra, *Discrete series for
semisimple Lie groups II*, Acta Math. 116 (1966), Lemma 23, pp. 33–34.
The paired statement in `UnitaryCartan` describes the relation of his
denominator to the Vandermonde and the normalization of the coefficient.
