# The identity parabolic at an isolated parameter

The local character and intertwining relations are those of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.6 and 1.10. The reduction
below uses `MixedIsolation` for the parameter and `Tempered.IsolatedCounts`
for the finite Fourier calculation. The latter calculation applies to any
assigned isolation with the stated comparisons, including the mixed case.

## Operators for the identity parabolic

`PacketTable.Transfers.Operators.WholeModel` asks for three properties of
the given operators at the identity parabolic.

* For each supported class, its model is equivalent to its induction.
* The normalized operator at the identity Weyl element fixes sections.
* On the inducing space, the extension at a residual component acts by the
  packet character evaluated there, for every occurrence of the class.

These are assumptions on the realization of the identity parabolic. The
extension is indexed by class, so the third property constrains repetitions.
Indeed, the Weyl element of any word is trivial and its component is the
original residual representative. Evaluating on sections proves the scalar
formula for the resulting self-map. The space of sections is nonzero by the
model equivalence and irreducibility. For two occurrences of one class,
evaluate the same operator on a nonzero section at each component generator.
Cancellation proves `WholeModel.constantOnFibers`. This permits repeated
occurrences carrying the same character.

`Presentation.wholeCounts` puts a single summand over each class and
preserves all occurrences. The equivalence and its inverse give the inclusion
and projection. Padding by the residual embedding is the identity, so the
pairing restricts correctly. For distinct good blocks every presentation is
this identity presentation. The formula on sections then proves the scalar
relation on every embedding of every summand. Given ECR2, the trace result
`alir_of_scalar` supplies the distributional intertwining relation.

## The mixed parameter for split SO₅

`LocalSystem.isolated_relations` uses an assigned isolation and the principal
and ordered comparisons with its provisional values. Single matching pairs
suffice for the ordered comparisons. Fourier inversion gives the character
relations on the same table, and the preceding argument yields both forms of
the intertwining relation. For `mixedPlane_relations` the duality condition
on paired models puts the two-plane sum in the distinct good range. This
application needs data only at that key. If a fibre there has the discrete
realization and earlier comparison of `LateComparison`, ECR2 allows extraction
of the unsigned trace and gives unitarity of all its packet members. The
isolation, transfer comparisons, operator inputs and global fibre remain
explicit hypotheses.
