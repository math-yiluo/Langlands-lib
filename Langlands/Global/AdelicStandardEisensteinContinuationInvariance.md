# Rational invariance of continued standard Eisenstein families

`Langlands.Global.StandardEisensteinFamilyRationalInvarianceStatement` concerns a
finite family of inducing functions for a standard parabolic \(P\), a compact
subgroup with Iwasawa decomposition for \(P\), and a common spectral holomorphy
domain \(D_E\). It assumes that the inducing functions are left invariant under
`parabolicQuotientSubgroup`, that the resulting family is scalar meromorphic in
coordinates with holomorphy on \(D_E\) at every adelic group point, and that the
family agrees with the prescribed finite linear combination of Eisenstein sums
on the standard regular chamber. The conclusion is pointwise left
\(G(F)\)-invariance at every parameter in \(D_E\). The coefficients occur in the
chamber identity. The meromorphy assumption applies to the combination.

## Source

Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
series* (2011), §2, printed p. 311 (PDF p. 320), defines the Eisenstein series
as the height-twisted sum over \(P(F)\backslash G(F)\) in the sufficiently
regular positive chamber. The sum is invariant under left rational translation
by reindexing those cosets. The statement here derives the same invariance
on a common holomorphy domain from the chamber identity and scalar meromorphic
uniqueness. The registered source is
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` with SHA-256
`760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.

## Lean proof

`exists_isStandardRegularParameter` assigns coefficient zero to each
fundamental weight indexed by a Levi simple root and coefficient
\(\max(R,0)+1\) to every other fundamental weight. The evaluation of this
sum against a simple coroot is the corresponding coefficient by
`pair_fundamentalWeight_coroot`. The sum belongs to the annihilator of the
Levi coroots. `parabolicSpacesComparison` identifies this annihilator with the
image of restriction from real parabolic characters. Complexifying a
preimage preserves its real part and gives a parameter satisfying the chamber
inequalities. `isOpen_setOf_isStandardRegularParameter` expresses the chamber
in complex coordinates as the finite intersection of strict inequalities for
continuous real linear forms.

For a rational point \(\delta\) and an adelic point \(g\),
`standardEisensteinFamilyRationalInvariance` applies
`eisensteinSeries_leftRationalInvariant` to each summand at \(\delta g\) and
\(g\). The standard parabolic structure supplies the Levi and unipotent
decomposition used by that reindexing theorem. The scalar families at these
two points then agree on the nonempty open chamber.
`IsMeromorphicInCoordinatesOn.eqOn_of_eqOn_open` carries the equality to
their common holomorphy domain.

`measurable_standardEisensteinFamily_of_regular` also gives Borel group
slices on the same chamber if each inducing function is continuous. Each
height-twisted function is continuous, and so is its translate by a fixed
coset representative. Measurability passes to the countable series and the
finite linear combination.
