# The standard Borel induced model

`KPCoverBorelInducedModelStatement` compares the smooth inducing spaces for
the standard Borel of adelic \(\mathrm{GL}_r\) on the cover and their
subspaces finite under the archimedean part of the standard maximal compact.
It assumes a positive-dimensional closed matrix representation for the
moderate-growth condition. The inducing data consist of a maximal abelian
subgroup of the torus preimage and a continuous character trivial on the
rational Levi lift and faithful on the covering kernel.

The comparison is derived from the rational power-center description of the
inducing subgroup. Under its maximality and power-center centrality hypotheses,
`kpCoverBorelInducingSubgroup` identifies the subgroup and gives the inducing
character as a rational extension of its restriction to the power center.
`kpEisensteinExponentExistence` supplies a real exponent for the restriction
under the local projection, coefficient exponent and rational splitting
hypotheses. The statement records this character data together with the
equalities of the two section spaces on the cover.

In the proof, `kpCoverBorelInducedModel` substitutes the subgroup identification
into the smooth comparison and applies `kpStandardBorelTorusSections_eq`.
It then intersects that equality with the same archimedean compact-finiteness
condition on each side. The equality `kpArchimedeanCompact_eq_comap_ofInfinite`
identifies the archimedean subgroups in the two presentations.
