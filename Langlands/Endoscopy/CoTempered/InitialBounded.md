# Pair induction with a bound on the packet table

`InitialBoundedStatement` is a derived form of the preceding derivative
and exponent-zero comparisons for the initial reduction in AGIKMS,
Lemma 7.2.2(2), p. 123. It also supplies the odd preceding derivative
`JacquetTable.Previous`. It is designed for a degree cutoff such as
`StarBounded.cut`, which retains the irreducible label space but can
remove packet occurrences above the bound. Requiring every nonzero
induction from the last retained degree to have its constituents in
that same table could fail.

Assume separation by parameters and old generator values within each
family of fixed degree parity. The statement has two implications.

* For a present block $(b,d)$ of length at least two,
  `InitialBounded.Segment` uses the centered segment, its two endpoint
  deletions and its interior. Their derivative rule and the faithfulness of
  induction by the interior are on all irreducible labels. Choose an
  additive natural weight on parameters and a bound on the family. One
  can use parameter dimension when available. Replacing a pair by its
  interiors must not increase this weight. `Within` requires the
  parameter and character restriction for a single induction only if the
  parameter after addition is within the bound. The multiplicity bound
  for the centered segment has the same qualification. Removal of a pair
  must give an input with room to add it back. The other inputs are
  nonvanishing of the first derivative at multiplicity two and the
  cuspidal derivative rule. These data give `Previous` and
  `EvenPreviousAt` at every occurrence.
* For a length-one class $b$, let $I$ be the retained induction.
  `InitialBounded.Unitary` imposes the unitary derivative rule on the
  full induction $A$ and `SinglePair` on $I$. Their columns agree if the
  retained column is nonzero or the full column contains a member of the
  family. The first derivative vanishes if a pair is absent, and if a pair
  is present there are lower bounds in both directions for removal. These
  rules are needed on families meeting the block or supporting $I$. For
  a discrete member with $b$ absent and retained column nonzero, assume
  also `InitialPairPacket` for $A$. The result is `InitialSupported` for
  $I$, including the ordinary derivative at zero and the isolated split.

The full induction can thus have nonzero output beyond the cutoff while
$I$ vanishes there. The conditions on the operators and their relation to
packets remain hypotheses.
