# The depth-zero consumer on the descended Bruhat–Tits building

`Langlands.Geometry.Building.ConstructedDepthZeroConsumerStatement` asserts
the existence of one `KPBuildingAssignment` satisfying the corrected
Definition 4.1.26. It covers nonarchimedean local fields \(F\) of either
characteristic in universe `u` and connected reductive affine group
schemes \(G\) over \(F\). For each such \(F\) and \(G\), the datum of that
assignment satisfies both `SatisfiesUnramifiedDescent` and
`DepthZeroConclusions`. The descent clause uses the set equality of
affine roots in the certificate's formulation of UR 3.
[Completion certificate](../BruhatTitsCompletionCertificateStatement.md)

For each facet of the assigned reduced building, `DepthZeroConclusions`
identifies the parahoric with the zero-fixer, shows that it is compact
and open, and identifies its quotient by the radical preimage with the finite
group of points of the reductive quotient. It gives inflation and smooth
compact induction of complex representations of that finite group. For
two finite-dimensional inducing representations, evaluation on the unit
functions identifies the intertwining maps with equivariant kernels of
finite double-coset support. [Depth-zero conclusions](Statement.md)

This proposition combines `BruhatTitsCompletionCertificateStatement` with
the conclusions of `DepthZeroConsumerStatement`. Validity supplies the
one-group axioms of the assigned datum through
`KPBuildingAssignment.IsAvailableFor.groupAxioms`. The parahoric,
reduction map and inductions therefore use the facet models of the same
datum that satisfies the descent certificate. The mathematical inputs
are Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 9.2.7 and §9.5 for descent and availability, and §13.2.6 for
reduction, with corrected Definition 4.1.26 from the authors' corrections
of 1 November 2024. The compact induction and kernel correspondence
specialize Vignéras (1996), I.5.1–5.2 and I.8.5. [Depth-zero statement and sources](Statement.md)
