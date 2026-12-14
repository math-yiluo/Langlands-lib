# Nonvanishing of the exceptional Eisenstein residue

`kpExceptionalResidueNonvanishingStatement` proves that for the exceptional data in
`KPExceptionalResidueNonvanishingStatement` there is a section
$f \in \mathcal F_0(\omega)$ with $\theta(f) \ne 0$. The argument uses the
constant term of the residue as in Kazhdan and Patterson, *Metaplectic forms*,
§II.1, pp. 113–115.

First `kpExceptionalResidueNonvanishingKFinite` applies
`kpExceptionalResidueNonvanishingKFiniteReduction` to three results on sections
finite under the archimedean compact subgroup. The continuation theorem
`kpEisensteinContinuationKFinite` supplies the intertwining family for the long
Weyl element. The reduction intersects its domain with that of the given
Eisenstein family, preserving the residue limit. On this common domain
`kpExceptionalGlobalKernelKFinite` gives a normalized long residue
$\widetilde I$ with $\ker \theta = \ker \widetilde I$ on these sections.
By `kpExceptionalLongIntertwinerNonvanishingKFinite` some such $f$ satisfies
$\widetilde I f \ne 0$. Hence $\theta(f) \ne 0$.

Finally `kpExceptionalResidueNonvanishing_of_kFinite` restricts the smooth
section hypotheses on the chamber formula, meromorphy and residue limit to
the compact-finite subspace. The witness obtained there is a smooth section,
and its value under the original residue map is unchanged.
