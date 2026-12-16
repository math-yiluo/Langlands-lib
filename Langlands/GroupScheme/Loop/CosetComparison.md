# The image of the coset map

`Langlands.GroupScheme.Loop.CosetComparisonStatement` combines two
comparisons for a single disc. The field formula is the one underlying
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.1, p. 39.
The image description on general rings isolates the obstruction to
using that formula.

* `CosetImageStatement` takes a commutative ring \(k\), a flat locally
  finitely presented group scheme \(G\) over \(k[[t]]\), and any
  \(k\)-algebra \(A\). The map `ofCoset` from loops modulo the image
  of positive loops to classes of framed torsors is injective. A class
  represented by \((P,\alpha)\) lies in its image exactly when \(P\)
  admits a section over \(A[[t]]\). This section need not restrict to
  the prescribed punctured section \(\alpha\).
* `FieldCosetComparisonStatement` assumes \(G\) smooth and affine.
  For a field \(K\) over \(k\), the same map
  \[
     G(K((t)))/G(K[[t]])\longrightarrow \operatorname{Gr}_G(K)
  \]
  is bijective if \(K\) is algebraically closed, or if \(K\) is
  finite and the special fibre of the group over \(K[[t]]\) is
  connected. The latter condition is stated using the residue field
  of \(K[[t]]\).
