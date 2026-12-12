# Common holomorphy for Kazhdan–Patterson torus sections

`Langlands.KazhdanPatterson.kpCoverTorusCommonDomain` proves the common-domain statement
for Eisenstein series and intertwining operators of compact-finite split torus sections
on the adelic Kazhdan–Patterson cover of every positive degree, including degree one.
The domains are given by the root hyperplane families from the level-uniform
intertwining singularity theorem.

The proof applies `kpCoverTorusCommonDomainReduction` once. The general finite central
covering results `Langlands.Covering.CentralCover.coverEisensteinTheorem` and
`Langlands.Covering.CentralCover.coverTorusConstantTermCriterion` supply its first two
hypotheses with both universes set to `u`. The theorem
`kpCoverTorusIntertwiningSingularities` supplies the third at the same Kazhdan–Patterson
datum. The statement and its specialization of the general common-domain reduction
are described in [KPCoverTorusCommonDomain.md](KPCoverTorusCommonDomain.md).
