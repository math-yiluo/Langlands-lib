# The constant term of a parahoric order slice

Let \(F\) be a nonarchimedean local field with a supplied uniformizer,
\(K=\mathrm{GL}_n(\mathcal O_F)\), \(I_C\) the parahoric of a block shape
\(C\), and \(P=LU\) the standard parabolic of a block shape \(B\).
`distribution_constantTerm_parahoricOrderSlice` evaluates the normalized
constant term of the index-normalized determinant slice of the order of
\(I_C\) against a Levi distribution invariant under conjugation by
\(K\cap L\). The compact and radical Haar measures give \(K\) and
\(U\cap K\) volume one, respectively.

Each minimal representative \(w\) contributes the value of the
Levi distribution on `parahoricOrderSliceLeviTest`, multiplied by the
product of block indices from `relIndex_conjugate_permutation_eq_prod`.
The pointwise formula `parahoricOrderSliceLeviTest_apply` gives the
half modulus times the reciprocal upper-block left multiplication
determinant on the pulled-back slice and zero elsewhere. The block
indices use the coordinate chains of \(C\) pulled back by \(w\) and
restricted to the separate blocks of \(B\).

The proof uses the inverse permutation matrix \(r\) to represent
\(P r I_C\). Conjugation by \(K\cap L\) leaves the distribution
unchanged, so averaging over \(K/I_C\) can use the same radical
integral on every coset in \(P r I_C\). The number of these cosets
times the mass of \(U\cap r I_C r^{-1}\) is the relative index in
\(K\cap L\). The compact averaging measure cancels the index in
`parahoricOrderSliceTest`. The formula for the radical integral and the
factorization of the relative index then yield the sum.

J.-L. Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires: un lemme fondamental*, Canadian Journal of Mathematics 43 (4)
(1991), 852–896, Lemmas IV.3–IV.4, pp. 864–866.
