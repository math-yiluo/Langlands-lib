# Lifting a complement in a projective module

`Langlands.Algebra.augmentationFree` proves `AugmentationFreeStatement`.
Let \(J\) denote the augmentation ideal of \(A\), and let \(M=E\oplus JM\)
as \(F\)-vector spaces. The tensor product \(T=A\otimes_F E\) is a left
\(A\)-module through its first factor.

## Generation modulo nilpotent multiples

If \(N\) is an \(A\)-submodule of \(P\) and \(P=N+JP\), then
\(P=N+J^nP\) for every natural number \(n\). The case \(n=0\) uses the
unit. For the step, substitute the induction hypothesis into \(JP\) and
use \(JN\subseteq N\) and \(J(J^nP)=J^{n+1}P\). For a nilpotence exponent,
this gives \(P=N\). In Lean `top_of_nilpotent` carries out this calculation
in the lattice of \(F\)-subspaces, so each product means a span of multiples.

## Applying generation twice

The action induces \(\mu:T\to M\) by the tensor product construction for a
scalar tower. Its range contains \(E\) by evaluating on \(1\otimes e\).
The generation argument shows that \(\mu\) is surjective. Projectivity of
\(M\) now gives an \(A\)-linear section \(s:M\to T\).

Every \(x\in T\) is congruent to \(1\otimes e\) modulo \(JT\) for some
\(e\in E\). In `tensor_mod_augmentation` the pure tensor step uses
\[
 a\otimes y-1\otimes \varepsilon(a)y
   =(a-\varepsilon(a)1)\,(1\otimes y)\in JT,
\]
and representatives add. If \(\mu x=0\), applying \(\mu\) to
\(x-1\otimes e\) gives \(-e\in JM\) by linearity on sums of multiples.
Disjointness gives \(e=0\), so \(\ker\mu\subseteq JT\).

For each \(x\in T\), the difference \(x-s(\mu x)\) belongs to this kernel.
Consequently \(T=s(M)+JT\). The generation argument makes \(s\) surjective,
so \(\mu s=1\) also proves injectivity of \(\mu\). The resulting equivalence
has the required values on pure tensors.

This proves the algebraic fibre calculation motivated by Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), Lemma
7.4.11, pp. 121–122. The second application of generation replaces the
finite-dimensional count there and uses only projectivity of the fibre.
