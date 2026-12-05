# Spherical majorants on the intertwining quotient

The section `inversionSection` takes values in lower unipotent matrices.
The signs in the Weyl representative act by diagonal units and leave the
spherical weight unchanged. With the quotient chart from
`UnnormalizedQuotientMeasure`, `integrable_spherical_inversionSection`
applies the Library's Gindikin–Karpelevich integrability theorem to a
spherical function satisfying the root inequalities.

For a section value factored as \(p k\), the Levi projection of \(p\) controls
the coefficient growth. In an upper triangular Iwasawa factorization the
norm of the unramified twist times the half-modulus comes from the
diagonal torus. This uses triviality of these characters on the common
norm kernel, which contains the relevant upper unipotent projections and
compact projections. `weight_le_spherical` combines this fact with the
matrix minor bound.

`betaChar` increases the spherical character ratios to absorb a power
of the matrix norm and a neighbourhood of a given character. The region
`decayRegion` is open by continuity of its finitely many root inequalities.
`isLocallyUniformQuotientDecayOn_singleton` supplies the pointwise weight bound
with one majorant on a neighbourhood of the centre. That majorant is integrable
when the centre lies in `decayRegion`.
