# Completing the distinguished orbit to a finite family

`Langlands.Endoscopy.SplitBC.splitPrincipalFamily` proves
`SplitPrincipalFamilyStatement` for the split symplectic and odd special
orthogonal groups.

## Representatives

Write the given torus element as the diagonal attached to $t$. Transposing
the simple root conjugation identity at $t^{-1}$ gives the action on each
negative simple vector. Its scalar is $\alpha_i(t)^{-1}$ for the corresponding
simple root $\alpha_i$, including the vector with the short-root factor in
type B. This realizes the given $X$ as an opposite simple sum with nonzero
coefficients $c_i$.

Use $c$ as the initial coefficients for `principalRepresentative`. By
`cyclicConjugacy` the orbit map from $F^\times$ hits every orbit of maximal
nilpotence index and is constant on square classes. The latter are finite
by `Langlands.GaloisCohomology.Local.finite_quotient_range_powMonoidHom`
applied to $2$, which is nonzero in the field even at residue characteristic
two. The range of the orbit map is therefore finite. Use that range itself
as the index type. Choose a parameter over each orbit, taking $1$ for the
orbit of $X$. Equality of orbits is equivalent to membership of one
representative in the other orbit, which gives uniqueness of the index.

## Measures and tests

The field has characteristic zero as an algebra over $\mathbb Q_p$, and
continuity of the adjoint action is `continuousAdjointAction`.
Keep the given quotient measure at $X$: the designated term is built
from $X$, $\nu$ and the given Haar measures, so its integral is the
prescribed orbital integral by definition. For each other representative,
its stabilizer is a closed matrix centralizer and is commutative by
`Principal.commute`. Its Haar measure is therefore right invariant.
Local compactness and second countability of the matrix group give
regularity of the given group Haar measure. `compatibleMeasureExists`
then supplies a compatible quotient measure for the same group measure.
`splitOrbitConvergence` gives the integrability required for each
`OrbitTerm`, with weight set to one.

The maximal index calculation is `splitCentralizer`. The uniqueness of
the orbit index and the measures stored in the terms give `OtherRegular`
for distinct indices. For each index the orbital integral agrees on all
tests with the distribution of `splitOrbitIsolation`, transferring
invariance, the support formula, square homogeneity, and the normalized
tests excluding every other nilpotent orbit.
