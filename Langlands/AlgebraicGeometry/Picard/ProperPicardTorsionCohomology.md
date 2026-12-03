# Picard torsion and constant étale cohomology

Let $X$ be proper over an algebraically closed field $k$, and let $n$ be a
natural number whose image in $k$ is nonzero.
`nonempty_picardTorsion_addEquiv_constantZModH1` gives an additive
equivalence between $\operatorname{Pic}(X)[n]$
and $H^1_{\mathrm{ét}}(X,\mathbf Z/n\mathbf Z)$.

The proof uses `Pic.toCohomologicalPicardGroupAddEquiv` on the subgroup of
$n$-torsion. The proper-scheme Kummer comparison
`nonempty_addEquiv_sheafH_rootsOfUnitySheaf_one_of_isProper` identifies that
subgroup with $H^1_{\mathrm{ét}}(X,\mu_n)$. Properness gives a finite
$k$-algebra of global functions, whose units are $n$-th powers under the
field and invertibility hypotheses. The choice of a primitive $n$-th root
of unity in $k$ then gives `Scheme.constantZModIsoRootsOfUnitySheaf`.
Applying the degree-one cohomology functor to this isomorphism finishes
the comparison. [Stacks Project, Tag 03PK](https://stacks.math.columbia.edu/tag/03PK)

`constantZModCohomologyAddEquiv` composes `Etale.cohomologyEquiv` for a
universal homeomorphism with the identification of the pullback of a
constant sheaf with the constant sheaf on the source. It applies in
all degrees. [Stacks Project, Tag 03SI](https://stacks.math.columbia.edu/tag/03SI)

The reduction map $X_{\mathrm{red}}\to X$ is a surjective closed
immersion, hence a universal homeomorphism. The preceding comparisons
give `nonempty_picardTorsion_addEquiv_reduction` by transporting the two
$n$-torsion groups through constant étale cohomology. The conclusion is
existence of an additive equivalence.
[Stacks Project, Tag 054M](https://stacks.math.columbia.edu/tag/054M),
[Stacks Project, Tag 0CE6](https://stacks.math.columbia.edu/tag/0CE6)
