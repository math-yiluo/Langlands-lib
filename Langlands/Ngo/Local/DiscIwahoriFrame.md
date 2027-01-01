# A uniform Borel frame for coefficient derivatives

Let \(K/k\) be an extension of fields with \(K\) separably closed. Write
\(O=K[[X]]\), let \(F\) be a fraction field of \(O\), and let \(G/k\) have
a split pinning. Write \(B,T,U\) for its positive Borel, torus and positive
unipotent subgroup, respectively.

`Langlands.Ngo.Local.DiscIwahoriFrameStatement` asserts that any \(j\in G(F)\)
has a factorization \(j=bu\) with \(b\in B(F)\) and \(u\in G(O)\), such
that the reduction of \(u\) belongs to \(n_K B(K)\) for some
\(n\in N_G(T)(k)\). This single choice works for all \(k\)-derivations
of \(K\), encoded as sections into the dual numbers.

For each such section there are compatible extensions to \(O\) and \(F\)
acting coefficientwise on \(O\). For the associated logarithmic derivatives
\(v=j^{-1}\partial j\) and \(w=u^{-1}\partial u\) the following hold.

* \(w\) lies in the Iwahori Lie lattice. It is integral and its reduction
  is in \(\operatorname{Lie}(B)(K)\).
* \(z=\operatorname{Ad}(u)(v-w)\) lies in \(\operatorname{Lie}(B)(F)\).
  It differs from an element of \(\operatorname{Lie}(T)(O)\) by an element
  of \(\operatorname{Lie}(U)(F)\).

This auxiliary result for the fixed flag dimension problem in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47,
combines properness of the flag variety, the residue Bruhat decomposition
and logarithmic integrality for the split torus. The assertion about \(z\)
controls its toral part. Its unipotent part may have poles.
