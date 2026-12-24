# Ordered products and interchange

This is an internal generation argument for the comparison on the
tempered and co-tempered intersection in AGIKMS, §5.4, Theorem 5.4.1,
pp. 102–103. It connects [the simultaneous transfer
charts](LocalReferenceImage.md) to `LocalSystem.OverlapSpans` of
[the component construction](ComponentAubert.md).

For a `ReferenceChart` write \(U\) for the projected ambient
coordinate. By `TransferCoordinate.fixed`, every element of \(U\)
is fixed by the diagram automorphisms at that coordinate. This follows
by lifting to a simultaneous family. `ProductClasses` is the subset
of \(U\) whose selected regular values are products of the two
readings of projected principal classes.

`ProductTests` gives two sufficient sets of hypotheses. In each, a
linear map \(R\) from Schwartz–Bruhat tests on a product to the
ambient stable quotient has range containing \(U\).

* In the ordinary case the factors are the two identity subgroups.
  Every pure tensor must map to `ProductClasses`. The finite tensor
  expansion of each test then gives `Generated`.
* In the interchange case use the positive identity subgroup twice.
  Assume that some diagram automorphism \(\tau\) interchanges
  \(R(f\otimes g)\) and \(R(g\otimes f)\). Only \(R(f\otimes f)\)
  is required to lie in `ProductClasses` for every \(f\).
  To expand \(q\in U\), represent it by a test and expand the test
  in pure tensors. In \(q+\tau q\), a mixed term contributes the
  image of
  \[
     (f+g)\otimes(f+g)-f\otimes f-g\otimes g.
  \]
  This belongs to the required span. Fixedness gives \(2q\) on the
  left, and the coefficient field is complex.

`LocalSystem.OverlapProducts` requires these charts and product
hypotheses at each component element for tempered and co-tempered
keys over the chosen extension through the specified degree.
`overlapSpans_of_products` deduces the test span.
`referenceTests_of_products` also uses the component induction
hypotheses `Below` and `ComponentEarly`, together with
`TemperedGeneratorTests`, to supply the original packet actions.
`overlapSpans_of_orbits` and `overlapSpans_of_image` provide direct
applications of the two earlier span criteria. The analytic
realizations and product hypotheses remain inputs.
