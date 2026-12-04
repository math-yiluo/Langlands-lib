# Induced tori over a common splitting field

`InducedCommonSplittingStatement` states, and `inducedCommonSplitting`
proves through `IsInducedTorus.baseChange_of_common_splitting`, that an induced
torus over \(k\) stays induced over \(K\) when the fields embed in a
common overfield \(M\) containing a finite Galois splitting field
\(L/k\) of the torus. The overfield is assumed finite Galois over
\(K\).

The original induced torus has a permuted character basis over \(L\).
Because the torus is split over \(L\), the actual character extension
from \(L\) to \(M\) is bijective. The canonical tower isomorphism
identifies that extended lattice with the lattice of the upper
torus over \(M\). An automorphism over \(K\) acts on the basis by
its restriction to \(L\), and hence permutes the transported basis.

The permuted-basis definition comes from Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Definition 2.5.1.
The registered source is `kaletha-prasad-2023-bruhat-tits-new-approach`
with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The base-change assertion is derived from the character-lattice
form of the definition.
