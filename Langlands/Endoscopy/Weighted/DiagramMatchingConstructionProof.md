# Proof of the construction of the compact matching family from the ambient diagram

This module proves `DiagramMatchingConstructionStatement` from
`Langlands.Endoscopy.Weighted.DiagramMatchingConstruction` as the theorem
`diagramMatchingConstruction`. The statement combines the Levi
construction of Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §5.2, pp. 147–150, the correspondence of §5.3, pp. 150–151, and
the rational representatives of §5.4, pp. 152–154, through (4). Its
conventions and hypotheses are on the
[paired statement page](DiagramMatchingConstruction.md).

## The theorem (`diagramMatchingConstruction`)

The statement module already proves the reduction
`DiagramMatchingConstruction.of_components`, which derives
`DiagramMatchingConstructionStatement.{a,b,d,e,m,v}` from five component
propositions. The theorem `diagramMatchingConstruction` applies this
reduction to the five component proofs listed below.

| Component proposition | Proof | Module |
| --- | --- | --- |
| `DiagramCentralizerLeviStatement` ([statement](DiagramCentralizerLevi.md)) | `diagramCentralizerLevi` | `Langlands.Endoscopy.Weighted.DiagramCentralizerLeviProof` |
| `DiagramGeometricAlignmentStatement.{v}` ([statement](DiagramGeometricAlignment.md)) | `diagramGeometricAlignment` | `Langlands.Endoscopy.Weighted.DiagramGeometricAlignmentProof` |
| `DiagramGeometricClassStatement.{0,v}` ([statement](DiagramGeometricClass.md)) | `diagramGeometricClass` | `Langlands.Endoscopy.Weighted.DiagramGeometricClassProof` |
| `DiagramMatchingClassesStatement.{a,b,d,e,m,v}` ([statement](DiagramMatchingClasses.md)) | `diagramMatchingClasses` | `Langlands.Endoscopy.Weighted.DiagramMatchingClassesProof` |
| `DiagramCommonClassesStatement.{v}` ([statement](DiagramCommonClasses.md)) | `diagramCommonClasses` | `Langlands.Endoscopy.Weighted.DiagramCommonClassesProof` |

Lean instantiates the geometric class statement at universe `0` for its
field and `v` for the twisted space. The matching classes statement uses
all six universes of the target. The theorem is
universe polymorphic in the same six universes `a, b, d, e, m, v` as
`DiagramMatchingConstructionStatement`.

## The reduction (`DiagramMatchingConstruction.of_components`)

For the reader's orientation, the proof of the reduction in the
statement module proceeds as follows from the hypotheses of the target.

1. The Levi statement, applied to the Levi position `A` and the two
   rational chambers, gives the pinnings `p, n`, the upper face for `w`
   and the lower face for `g`, the inner and shift data with the based
   condition, the commuting square with the ambient cover, the preimage
   identity and the torus and root coordinate identities.
2. Applying the centralizer comparison hypothesis to `n` and the lower face
   gives geometric comparisons. The alignment statement, with quasi-splitness
   of the source, the lower chamber, the twist and projection identities
   and the inverse identity for the restricted pushforward, realizes them
   rationally by a comparison, a differential and charts realizing that
   differential, with an alignment along the shift data.
3. `DiagramReferenceRegular.conjugate` moves the root test from the
   original argument to its conjugate by the positioning element `V.y`.
   `DiagramReferenceRegular.regular` then moves it to the chosen charts.
4. `IntegralMatching.exists_at`, using the geometric class and the
   matching classes statements, gives the matching data at the positioned
   argument with the class enumeration on the original row.
5. `CommonTwists.exists_of_matching`, using the common classes statement
   with the group bound, quasi-splitness of `b₀`, the rational chambers of
   the two faces and the based condition, gives the common
   representatives at all surviving twists.

The data of steps 1–5 are the fields of `DiagramMatchingConstruction`.
