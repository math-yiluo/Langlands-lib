# Automorphy of compact-finite Kazhdan–Patterson inducing sections

`kpArchimedeanFiniteEisensteinSections` is the submodule of the inducing space
\(\mathcal F_0(\omega)\) consisting of vectors finite under the preimage of
the standard archimedean compact subgroup. The compact-finiteness condition
agrees with that for the adelic scheme points of \(\mathrm{GL}_r\) by the
matrix comparison. The inducing space is from Kazhdan–Patterson,
*Metaplectic Forms*, II.1, pp. 108–109.

The cover data are a tame-level restricted-product cocycle over a number
field, with commutative coefficients killed by a positive integer \(n\).
The local extensions are topological groups, the lifted levels are open at
almost every place, the local projections are local homeomorphisms, and the
supplied rational homomorphism projects to the diagonal embedding. The two
theorems assume `IsKPEisensteinCharacter` for \(\omega\) and a real tuple
\(l\) satisfying `IsKPEisensteinExponent`, which specifies the norm of
\(\omega\) on the power-center preimage in terms of diagonal idele norms.

The spherical majorant bounds the norm of the section by the Iwasawa weight
with exponent \(l+\rho_B\). Setting the first factor to the identity in the
right translation bound for this weight gives a polynomial bound in the
standard matrix height. The standard height is dominated by a power of
the height of the supplied positive-rank closed matrix representation,
which is a fixed positive multiple of its source norm. In rank zero the
weight is constant on the trivial matrix group. This proves
`kpEisensteinSection_hasCoverModerateGrowth`.

The inducing law gives invariance under the lifted adelic unipotent radical
and rational Levi. Continuity, smooth archimedean slices and finite level
come from membership in the inducing space. The finite-dimensional matrix
center orbit of each section yields a single annihilating ideal of finite
codimension for the action on the plot-smooth slices. Together with
compact-finiteness and moderate growth these give
`isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections`, the
condition of Mœglin–Waldspurger I.2.17 with the cover lifts from I.1.3.
The scheme center action uses the supplied relative smoothness proof and
`AdelicDifferentialCommutator` for its archimedean atlas.
