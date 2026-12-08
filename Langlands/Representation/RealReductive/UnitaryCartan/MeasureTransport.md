# Transport of unitary orbital measures

The stable sum in Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*, manuscript pp. 2.20–2.21, uses ordinary conjugacy classes with compatible measure normalizations. This module transports the measure packages of `UnitaryCartan` between conjugate representatives.

`HasTraceDensity.map_of_algEquiv` pushes the exponential-box density through a homeomorphism compatible with a matrix algebra equivalence. The linear equivalence on the Lie subspaces transports a basis and preserves the coordinates of the box. The algebra equivalence commutes with the exponential, so the two boxes have the same mass for the corresponding measures. Preservation of the trace form identifies the Gram determinants, giving the same density scale in the limit.

`OrbitMeasures.conj` applies this result to conjugation by a unitary matrix, which maps the skew-adjoint commutant onto the skew-adjoint commutant at the conjugate point. The quotient is transported by left translation so that the points at which the orbital integrand is evaluated agree. The quotient conjugation theorem preserves compatibility with the same left-invariant ambient measure. The resulting equality for all orbital integrals is `OrbitMeasures.exists_conj`.

In the definite signature every Weyl permutation is realized by conjugation. `CompactFormMeasures.exists_permuteUnitaryAngles` pushes forward the compact centralizer Haar measure under this conjugation, which preserves its total mass, and uses the original torus measure. This preserves the compact-form volume ratio in the ordinary limit formula.
