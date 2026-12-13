# Block coordinates after splitting the coefficients

`PartnerProjection.diagram` collects the point model of a split block similitude group with its diagonal, triangular and unitriangular tests. The last test uses the kernel of the diagonal projection on the triangular subgroup.

For an algebra $S$ over $R$, `PartnerProjection.baseChangeDiagram` needs a partner projection only on the extended coefficient family $S\otimes_R E_w$. It provides the same three tests for the actual pullbacks of the group, triangular subgroup and diagonal group. The proof transports the split diagram along the three `AdjointPattern.baseChangeIso` isomorphisms. The two inclusion squares compose to give the square for the diagonal subgroup in the ambient group. The compatibility of diagonal projection identifies its kernel by the test in `Diagram.ofIso`.
