# Cuspidal support for genuine irreducible representations of covers of GL

The theorem `Langlands.KazhdanPatterson.kpCuspidalSupport` proves
`KPCuspidalSupportStatement.{u}`. For each genuine irreducible
representation, it gives an irreducible genuine quasicuspidal inducing
datum unique up to association. It also proves the equivalence of
association, equality of Jordan–Hölder factors, a common irreducible
subquotient and a nonzero intertwiner. It covers every local field, rank,
degree, cocycle, local splitting and faithful character specified by the
statement.

The proof applies `kpCuspidalSupport_of_leviTheory` to the parabolic
geometry, cuspidal theory and Jordan–Hölder comparison theorems for
covered standard Levis: `kpLeviParabolicGeometry`
([`CoverLeviParabolicGeometryProof`](CoverLeviParabolicGeometryProof.md)),
`kpLeviCuspidalTheory`
([`CoverCuspidalTheoryProof`](CoverCuspidalTheoryProof.md)) and
`kpLeviCuspidalJordanHolder`
([`CoverCuspidalJordanHolderProof`](CoverCuspidalJordanHolderProof.md)).
The reduction uses the Levi
indexed by all simple roots to identify the two induction models.
It translates vanishing of the proper Jacquet modules and recovers
genuineness of the inducing representation by evaluating a nonzero
induced function in the image of the embedded representation. It then
transports the association and intertwining statements and assembles the
four conditions as a `List.TFAE`.
See [`CoverCuspidalSupportReduction`](CoverCuspidalSupportReduction.md).

The original proposition is Kaplan–Lapid–Zou, *Classification of
irreducible representations of metaplectic covers of the general linear
group over a non-archimedean local field*, Proposition 5.6, printed
p. 1070 (PDF p. 30), `kaplan-lapid-zou-2023-classification`, SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`.
[DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
