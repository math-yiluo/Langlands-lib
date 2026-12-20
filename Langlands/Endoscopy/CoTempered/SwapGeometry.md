# Tempered induction before and after the Aubert swap

In AGIKMS, *Local intertwining relations and co-tempered A-packets*,
§§5.4 and 6.2–6.3, the induction from the original tempered packet has
two uses. Its constituents determine the dual decomposition. In the
one-block case its reflection operator also enters the comparison of
eigenvalues in Lemma 6.3.2.

`SwapGeometry` fixes a presentation \(p\) of the co-tempered parameter
and a presentation \(q\) of its tempered source with the same block
count. The residual parameter of \(p\) must be co-tempered. Its degree is
bounded by the ambient degree by the balance equation. Its tempered
source is the residual key of \(q\), and the two inclusions on component
groups must satisfy `Aligned`. For each assignment of the residual
occurrences and each realized tempered splitting, `images` requires the
additive duality functor and its identifications on the induction and
on each constituent, as in `InductionImages`.

For a residual tempered occurrence \(d\), `inducing` takes its class
after transport to the source of the residual row and application of
the occurrence assignment. `Reflection` requires normalization on
\(q\) and a comparison of the two whole induced representations for
each such \(d\). This includes preservation of full-group endomorphisms
under duality and the ordinary or componentwise comparison data. It
does not choose a correspondence of the two summands.

`SwapGeometryStatement` assumes the local packet and tempered inputs,
bijectivity of the tempered pairing through the ambient degree, and an
assigned Aubert family. At the given group or one of strictly smaller
degree it asserts the following for a co-tempered key.

* Its packet is multiplicity-free.
* If every presentation admits `SwapGeometry`, the row satisfies
  `DualInduction`, including the splitting with the prescribed labels.
* For a realized one-block splitting, `SwapGeometry`, `Reflection` and
  the distinguished scalar tests give `DiagramStages` for that very
  splitting. The original inducing occurrence used for the comparison
  can be found because residual assignment is a bijection and every
  class in support occurs.

This is a conditional reduction. The comparison isomorphisms,
normalization and distinguished scalar tests are inputs to the
one-block assertion.
