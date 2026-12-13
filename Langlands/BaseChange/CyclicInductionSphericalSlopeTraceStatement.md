# Spherical compact traces for cyclic induction

Let \(E/F\) be an unramified cyclic extension of \(p\)-adic fields of degree
\(r>0\), and let \(\kappa\) be a continuous circle character of \(F^\times\)
with kernel the norm subgroup. Write \(m=es\), \(N=rm<p\), with \(e,m>0\),
and let \(d\in\mathbb Z\) be coprime to \(e\). Fix a spherical function
\(\varphi\) on \(\mathrm{GL}_N(F)\). The map \(b\) to the spherical algebra
of \(\mathrm{GL}_m(E)\) satisfies `IsUnramifiedInductionHeckeHom`. On Satake
parameters this replaces each entry by the full multiset of its \(r\)-th
roots when evaluating \(\varphi\) to compute the transform of \(b\varphi\).

`IsCyclicInductionSlopeTrace` specifies values \(t(\beta)\) for all partitions
of \(s\). Over \(F\) the representations are `partitionSteinbergProduct`
for the shapes of \(\beta\), with cyclic parameter \(\kappa(\pi)\) at the
chosen uniformizer. The witnesses give admissibility and determinant-twist
intertwiners. Their traces against the rotation tests of shape
\((r\alpha)^e\) (repetition) and exponent \(drs\), summed with any weights
on the partitions, give `howeGermShapePairing` of those weights with
\(\alpha\) times \((-1)^{Nd-ds}\). This is the normalization in
`IsCyclicCompactGermExpansion`. The values themselves are the twisted
distributions on `compactSlopeCutoff` of the spherical test, using
`sphericalHaar` of mass one on the standard maximal compact subgroup.
Over \(E\) use the same definition with rank \(m\), cycle length one,
trivial character and test \(b\varphi\).

`CyclicInductionSphericalSlopeTraceStatement` asserts
\(t_F(\beta)=t_E(\beta)\) for every partition. The two families of witnesses,
the uniformizers and the scaling elements of order \(-d\) are chosen
independently. The field universes are independent, with representation
parameters `.{u,v}` over \(F\) and `.{v,v}` over \(E\).

In Waldspurger's notation \(a=ds\), hence \(m/\gcd(a,m)=e\).
`compactSlopeDeterminantCutoff` identifies the two tests with the
single-slope restrictions at determinant orders \(ar\) and \(a\).
The statement specializes the corollary to the indicated rank bound and
expresses the normalization by the rotation traces. `cyclicPartitionGermNormalization`
relates these to the intertwiners induced from column-normalized operators.

J.-L. Waldspurger, [*Sur les intégrales orbitales tordues pour les groupes
linéaires*](https://doi.org/10.4153/CJM-1991-049-5), II.3, p. 857, V.11,
pp. 877–878, VIII.2–3, pp. 892–894, especially the corollary on p. 894.
Source `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`,
SHA-256 `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`.
