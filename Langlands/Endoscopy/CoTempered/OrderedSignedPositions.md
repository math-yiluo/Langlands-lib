# Signed parabolic charts for paired residual occurrences

`OrderedSignedPositionsStatement` reduces `OrderedAssembled.Comparisons`
to one choice of parabolic charts, identifications of the two inducing
representations at each residual occurrence, and tests on the normalized
operators for a single block. This is a derived step in applying the
opposite-induction comparisons of AGIKMS, Appendix B, to the scalar
relation of §§6–7.

`Position` uses one Levi subgroup \(M\) and parabolics \(R,Q\) for the
whole pair of presentations \(q,p\). The source chart includes transport
along the identification of the two ambient groups. The target chart
uses the identity. `Position.compare` changes the models of a full
comparison on the inductions of two Levi representations, using the
section comparisons and the two coefficient isomorphisms.

`Paired` allows two choices of the Levi comparison.

* When \(M\) lies in the identity subgroup, `insideLabel` uses the chart
  in order \(R,Q\) and the rational packet dual on \(M\).
* When \(M\) contains the chosen reflection, `matchedLabel` uses the
  chart in order \(Q,R\) and the dual from the specified extension system
  with the induced Levi center correction.

In both cases the source is induced from \(R\), the target from \(Q\),
and the comparison uses the ambient character `Z.correction D`.
`Assigned` chooses the Levi label and the two coefficient isomorphisms
for each occurrence of the residual packet of \(q\). The target index is
its image under `residualEquiv` followed by the given equivalence of
occurrences. If \(p.t=1\), `Position.Tests` asks for the support criterion
of `OrderedSupportPieces.Tests` on the two full flips for every choice
of section comparisons. The conclusion gives a full comparison for each
occurrence and, in this single-block case, the required `Pieces`.

The statement assumes the section, support, ordinary induction and
two-piece lemmas. It leaves the charts, label identifications and
regularity tests as hypotheses.
