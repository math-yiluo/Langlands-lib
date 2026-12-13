# Products and descent of centre representatives

`BlockPointModel.IsPointProduct.pointsEquiv` records the multiplicative equivalence on tests induced by a system of product projections. In these coordinates centrality is equivalent to centrality in each factor. One direction uses test points supported on a single factor, and the other uses joint injectivity. Together with the product tests for range and monicity, this gives `center_represented` for a map assembled from centre representatives.

`center_represented_of_fpqc` descends a centre representative through a quasi-compact faithfully flat cover. The pullback of each test scheme gives an effective epimorphism, so cancellation proves monicity and detects the commutator identities. The reverse containment in the range follows by descent of factorization through a monomorphism, using the base change formulas for the centre and the range.

Over a field, `IsInducedTorus.center_of_represented` upgrades this result to a closed centre inclusion under the indicated affineness and finite type hypotheses. It uses the closed embedding theorem for monomorphic maps from tori.
