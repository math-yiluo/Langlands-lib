# Finite affine refinements adapted to a morphism

`exists_adaptedRefinement`: let \(X\) be a quasi-compact scheme with an affine open
cover \(W\), and let \(b\colon X\to Y\) be a morphism to a scheme with an affine
open cover \(V\). Then there is an affine open cover \(U'\) of \(X\) with these
properties:

- its index set is finite;
- its charts are nonempty;
- each chart lies in a chart of \(W\) (chart map \(\beta\));
- each chart lies in the preimage under \(b\) of a chart of \(V\) (chart map
  \(\delta\)).

## Proof

Every point \(x\) lies in an affine open \(A_x\) contained in
\(W_{\iota(x)}\cap b^{-1}V_{\iota(b(x))}\), where \(\iota\) picks the chart
containing a point (`exists_isAffineOpen_mem_and_subset`). By quasi-compactness,
finitely many \(A_x\) cover \(X\). Each contains its point \(x\), so it is
nonempty. The cover is assembled with `affineCoverOfOpens`.
