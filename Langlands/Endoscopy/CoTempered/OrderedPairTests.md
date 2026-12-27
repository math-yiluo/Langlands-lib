# Tests for a connected pair of packet inductions

`Langlands.Endoscopy.CoTempered.OrderedPairTestsStatement` gives
`OrderedConnected.Comparisons` for two presentations \(p,q\) and the
specified residual occurrence equivalence. This is an internal reduction
of the connected comparison used with AGIKMS Lemma 6.3.2. It separates the
one-block operator calculation from the signed Levi comparison needed at
other lengths.

Fix the packet rows, operators, rational realization and comparison of the
Aubert action with opposite induction. Assume the results collected in
`OrderedPairTests.Lemmas` on parabolic coordinates, detection of Levi duals,
deformations and passage to packet positions. Take a realization in the
sense of `OrderedLifts` for \(p\) over the common field, and for \(q\)
when \(p\) has one block. At other lengths require a nonarchimedean group
structure and a generic parabolic model for \(q\).

`OrderedPairTests.Tests` asks for a rational parabolic and two translating
elements. The embedded Levi and the kernel of the packet projection must
match the prescribed Levi and unipotent radical, using the original
parabolic for \(q\) and its opposite for \(p\). In every position realizing
these choices and their pointwise Levi equations, pair each occurrence
of the residual packet of \(q\) with its image under `residualEquiv` and
the given occurrence equivalence. Test their support classes as follows.

* When \(p\) has one block, require `Position.FlatTest` for the two actual
  normalized operators of `flipAll` in those classes. This includes the
  two Levi identifications, finite length, generic source irreducibility
  and the continuity and restriction requirements for both operator families.
* At every other length, require `OrderedPacketDual.Detects`, a nonzero
  intertwiner from the rational Levi Aubert image of the transported
  original coefficient to the corresponding coefficient of \(p\).

The conclusion supplies smooth finite-length induction models
for all paired occurrences, with the regular
comparison for the actual two self-maps when \(p\) has one block.
The existence of families satisfying the flat tests remains a hypothesis.
