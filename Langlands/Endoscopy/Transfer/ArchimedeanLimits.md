# Compact lifting and a dense family criterion for archimedean transfer

`Langlands.Endoscopy.Transfer.Archimedean.LimitsStatement` concerns one
archimedean norm datum, with the Lie group structures, measures, factor law
and compatibility of `ArchimedeanFiniteSums`. It assumes `OrbitalStatement`,
`MatchingStatement` and `FiniteSumsStatement` in the archimedean namespace.
It applies to twists and to the ordinary specialization with identity twists
and trivial source character. The source sums use `rawFactor` and full
stabilizers. Upstairs the tests transform by the inverse central character
and the support bound is on the group downstairs.

Fix one family of source and stable representatives on the ambient-regular
rows. Fix a set $P$ of smooth compactly supported source tests satisfying
`StageDense`. Each source test lies in the closure of the members of $P$
in some fixed compact support stage containing that test. The stage may
depend on the test. Its topology is uniform convergence on compact sets
of all words in the Lie derivatives, including the empty word.

The statement gives two equivalences with existence of a match for every
source test. Here a match satisfies `Matches` on every row for all choices
of representatives, including the zero condition for rows without norms.

* `CompactLifts` asks for one auxiliary support bound for every source
  support bound. For each compact family in that source stage there must
  be a compact family in the specified auxiliary stage that contains a
  match for each member of the source family. No choice of a continuous
  section is required.
* `CompactInequalities` tests only the members of $P$ in each compact family
  in each source stage. Write $a_i(f)$ for the transfer sum on row $i$ and
  $d_i(g)$ for the stable orbital integral with the fixed representatives.
  Given any finite row set $s$, complex coefficients $c_i$ and real $r$ with
  $r<\operatorname{Re}\sum_{i\in s}c_i a_i(f)$, some auxiliary test $g$ must
  satisfy $r<\operatorname{Re}\sum_{i\in s}c_i d_i(g)$. One support bound and
  one system of `WordBounds` work throughout the compact source family.
  Both bounds may depend on that family. The test $g$ may also depend on
  $f,s,c,r$.

These are internal consequences of the test space topology and the orbital
formulas. For the forward direction, continuous orbital evaluations give
closed linear spaces of matching pairs on fixed stages. A countable compact
exhaustion downstairs yields a cover of each source stage by projections of
these spaces. `LinearCover.open_stage` gives one open surjection onto the
source stage, and `exists_compact_lift_of_isOpenMap` lifts each compact
family. Projection to the auxiliary stage gives the first criterion.
Compactness bounds all derivative coordinates on compacts and so gives the
second criterion. Conversely a convergent sequence of approximants in a
stage, together with its limit, is compact. Existence of such sequences
follows from first countability and `StageDense`. Each strict scalar
inequality at the limit holds along a tail by continuity. Apply the second
criterion with this one compact family, then `FiniteSumsStatement` at the
limit. Verification of these inequalities for a particular factor is a
separate mathematical input.
