# Common orbital rows for ordered cuts

`OrderedCutModelsStatement` is a geometric criterion for the `cuts`
hypothesis of `OrderedAnalysis.Data` in the application of AGIKMS §6.5.
It concerns one representative `s` of a packet row `x` and a swap `d`.

For a conjugacy row, `terms` forms the multiset of its orbital terms.
Each term includes the representative, weight and quotient measure.
For an ordered endoscopic system, `triples` is the set of simultaneous
source, positive and negative multisets. It keeps the two factors in order.
The first assertion says that equality of these sets implies coverage
in the sense of `LocalGroup.OrderedOrbits.Covers`. Equality here asks for
the same representatives, even though coverage allows conjugate ones.

In the second assertion the models come from `PacketTable.Operators` over
a nonarchimedean local field of characteristic zero. The condition
`Standard` asks for standard rational cuts on connected groups and the
component induction formula on full even orthogonal groups. `Geometry`
imposes this condition on all three sets of cuts. It also supplies the
parabolic and Weyl relabeling, inner group kinds, product chart, local
solutions, grid span, Levi charts, radical condition, measured descent
and lifts with orbital and averaging formulas. `Common` supplies a group
chart on the original side and equality of the sets of triples whenever
the components, ordered group indices and twisting characters agree.

Assume the stated ordered transfer criteria, sign, connected induction,
orbital, matching and chart results, presentations throughout the table
and an ordinary catalog when the extension is trivial. The conclusions
are `Y.Inputs T.models` and `Y.OriginalRows d` for the same cuts `Y`.
The hypotheses retain the geometric realization of the orbital charts.
