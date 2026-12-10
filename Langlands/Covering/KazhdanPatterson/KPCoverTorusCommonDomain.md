# The common torus domain on the adelic Kazhdan–Patterson cover

`Langlands.KazhdanPatterson.KPCoverTorusCommonDomainStatement` specializes
`Langlands.Covering.CentralCover.CoverTorusCommonDomainStatementFor` to the datum of
`KPCoverTorusIntertwiningSingularitiesStatement`. The number field, matrix size, positive
covering degree, cocycle data, rational splitting and topological hypotheses are the same.
Degree one is included. For this datum the common-domain property concerns the
Eisenstein series and intertwining operators of compact-finite sections with split torus
inducing data.

`KPCoverTorusCommonDomainReductionStatement` assumes
`CoverEisensteinTheoremStatement`, `CoverTorusConstantTermCriterionStatement` and
`KPCoverTorusIntertwiningSingularitiesStatement`. It concludes
`KPCoverTorusCommonDomainStatement`. The domain supplied by the general reduction uses the
root hyperplane families from the third hypothesis.

The proof `kpCoverTorusCommonDomainReduction` equips the adelic extension with its topology
and topological group structure. It gives `coverTorusCommonDomainReduction` the finite
central projection from `isFiniteCentralCovering_kpCoverProjection` and the rational lift
from `isRationalLift_kpCoverRationalLift`, using
`WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift` for the splitting identity.
It then supplies the intertwining singularity property at this datum.
