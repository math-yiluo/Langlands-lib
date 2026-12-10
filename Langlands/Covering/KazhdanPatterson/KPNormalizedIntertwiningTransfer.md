# Finite transfer of height-normalized intertwining integrals

`KPNormalizedIntertwiningTransferStatement` concerns the flat family of an
Eisenstein section `f` and a permutation `w`. The unipotent coordinate
integral uses an additive Haar measure on \(\mathbb A_K\) giving
\(\mathbb A_K/K\) volume one. `kpNormalizedIntertwining` divides this
Bochner integral by the Weyl-transformed Iwasawa height. The integral is zero
where the integrand is nonintegrable and agrees with the classical integral
where it converges absolutely.

The output inducing data include a rational extension of the Weyl-conjugate
power-center character and star data satisfying `IsKPTorusStoneVonNeumannDatum`.
The section average uses an \(H\)-invariant probability measure on the
compact quotient \(H/(H\cap S_0)\), where \(S_0\) is the rational power-center
subgroup. At each evaluation point, a common finite set of rational torus
cosets recovers the height-normalized integral by summing its averaged
values at rational translates. All terms outside this set vanish for every
flat parameter.

`kpNormalizedIntertwiningTransfer` identifies the height-normalized integral
with the compact-picture integral. Compact-picture right covariance and the
finite level of `f` give a common level through
`eventually_mem_standardCompact`. The inducing law on the power center and
rational torus invariance give the transformation law for the rational
extension. `kpSectionAverageUniformInverse` then supplies the finite sum.

The result applies the inversion of the star average from D. A. Kazhdan and
S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
§II.1, p. 109, to the height-normalized integral family. The common finite
support is obtained from the level argument in the proof.
