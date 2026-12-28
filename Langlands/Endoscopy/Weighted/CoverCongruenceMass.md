# First congruence formula for compact mass

This is a finite calculation for the product normalization of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146.
Let \(p:S\to T\) restrict to a bijection between subgroups \(L\) and
\(M\), with \(M\) of finite index. `kernelIndexRatio_of_bijOn` proves
\[
 \frac{|\ker p|}{[T:pS]}=\frac{[S:L]}{[T:M]}
\]
using the `Nat.card` and `index` conventions for infinite groups and
indices. In fact \(L\) meets the kernel trivially. The projection formula
gives \([S:L]=|\ker p|\,[pS:M]\), and the common factor \([pS:M]\)
is finite and nonzero.

In a `CoverReduction` let \(Z,H,G\) denote the central torus, the
cover and the target, with first congruence subgroups \(Z_1,H_1,G_1\).
Let \(W\) be the integral central torus, \(U\) a compact subgroup of
the target containing \(z(W)\), and \(V=j^{-1}U\). For the restricted
product \(p:W\times V\to U\), `firstSource` is
\(Z_1\times(H_1\cap V)\). The first congruence bijection restricts
to a bijection from this subgroup onto \(G_1\cap U\). Indeed a lift
\((a,b)\) of \(x\in G_1\cap U\) with \(a\in Z_1\) has
\(j(b)=z(a)^{-1}x\in U\).

The target index is finite by compactness. Using the product formula
for relative indices and smooth reduction of \(W\),
`compactProduct_congruence` gives
\[
 \operatorname{kernelIndexRatio}(p)
   = |Z(k)|\,\frac{[V:H_1\cap V]}{[U:G_1\cap U]},
\]
where \(k\) is the residue field and \(Z(k)\) denotes the points of
the special fiber. In particular the computation allows \(U\) to lie
outside the integral subgroup of the chosen model of \(G\).
