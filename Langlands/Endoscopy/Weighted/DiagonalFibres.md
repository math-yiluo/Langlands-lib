# Freeness and the two marked points

Write \(A\) for a split diagonal chart and \(B\) for its fixed ring over
\(k\). Assume \(n>0\). For any nonzero commutative ring \(R\), any ring
homomorphism \(f:B\to R\) and any \(\xi,\eta\in\mu_n(K)\),
`rationalDeck_free` proves
\[
 f\circ d_\xi=f\circ d_\eta \quad\Longrightarrow\quad \xi=\eta .
\]
Here \(d_\xi\) is `rationalDeck` on functions. Give \(R\) the \(k\)-algebra
structure induced by \(f\). Using `splitEquiv`, extend the point to
\(A\to K\otimes_k R\). This target is nonzero by faithful flatness.
The two translates agree on scalar multiples of elements of \(B\), since
each split deck transformation is \(K\)-linear and restricts to the
corresponding transformation of \(B\). They therefore agree on all of \(A\)
by the Galois descent induction principle. Apply `deck_free`.

The \(K\)-point `marked` restricts the split point `origin` to \(B\).
Let \(F\) denote arithmetic Frobenius, \(T_F\) its semilinear transport on
\(A\), and \(m\) the trivial root of unity on the \(x=1\) chart and the
chosen primitive root on the \(y=1\) chart. The identity
\[
 F\circ\mathrm{origin}=\mathrm{origin}\circ d_m\circ T_F
\]
on the split ring follows on coefficients and the parameter immediately.
On the root variables it is the identity on ones or the defining
Frobenius relation for the pencil. Restricting to \(B\) removes \(T_F\)
and gives `frobenius_marked`. These calculations specify the two points
before forming a quotient.
