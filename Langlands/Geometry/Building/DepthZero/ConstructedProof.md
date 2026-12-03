# Proof of the depth-zero consumer on the descended Bruhat–Tits building

`Langlands.Geometry.Building.constructedDepthZeroConsumer` takes one
assignment `B`, its validity proof and its descent theorem from
`bruhatTitsCompletionCertificate`. For each nonarchimedean local field `F`
and connected reductive affine `F`-group `G` with reductivity proof `hG`,
`KPBuildingAssignment.IsValid.isAvailableFor` specializes validity to
that field and group. `KPBuildingAssignment.IsAvailableFor.groupAxioms`
then projects `SatisfiesGroupAxioms` for `B.datum F G hG`.

The proof applies `depthZeroConsumer` to that datum with the projected
axioms and pairs its conclusion with descent on the same datum. This
gives parahoric reduction, inflation and smooth compact induction for
each facet. For compact inductions from finite-dimensional complex
representations of the reductive quotient's residue-field points, it
also gives the description of intertwining maps by equivariant kernels
supported on finitely many double cosets.

[Statement and sources](ConstructedStatement.md) ·
[Completion certificate proof](../BruhatTitsCompletionCertificateProof.md) ·
[Depth-zero consumer proof](Proof.md)
