# Principal fiber averaging for an open subgroup on a Lie algebra slice

Let \(B\) be a closed subalgebra of a Hausdorff topological algebra
\(A\), and let \(U\subset B\) be invariant under \(B^\times\). For an
open subgroup \(\Gamma\subset A^\times\), let \(L\subset B^\times\) be
its pullback along the inclusion of units. Assume that conjugation
\(A^\times\times U\to A\) is open and that any ambient unit transporting
one point of \(U\) to another belongs to \(B\).

`subgroupLieSlicePrincipalAveraging` gives a surjective linear map
from Schwartz–Bruhat tests on \(\Gamma\times U\) to tests on the
\(\Gamma\)-saturation of \(U\) under the local compactness, total
disconnectedness and Borel hypotheses of
`SubgroupLieSlicePrincipalAveragingStatement`. Its value at \(gyg^{-1}\)
is the integral of \(h\mapsto a(gh,h^{-1}yh)\) against the chosen left
Haar measure on \(L\). The open conjugation map restricts to an open
map on \(\Gamma\times U\). The full-group fiber description identifies
the transporter for two representatives \((g,x),(k,y)\) in this
product with the image of a slice unit \(h\). Since \(g,k\in\Gamma\),
the equality \(h=g^{-1}k\) in the ambient unit group places \(h\) in
\(L\). This gives principal fibers for the restricted map.

`isClopen_subgroupSliceSaturation` also shows that when \(\Gamma\) is
normal and the full saturation is clopen, the subgroup saturation is
clopen. Its preimage under the full slice map has first coordinate in
the open subgroup \(\Gamma B^\times\). The image of this preimage and
the image of its complement are open by the full slice map.

Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups* (1999), Corollary 2.3, printed pp. 14–15, supplies
the submersive full-group slice map. The proof of Lemma 3.9, printed
p. 23, uses a surjective test pushforward characterized by a volume
identity. The principal-fiber Haar averaging construction here
extends that step to an open subgroup and its pullback in the slice
units, for a subgroup version of Theorem 4.4, printed p. 31.
