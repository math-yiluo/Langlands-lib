# The \(p\)-divisible group of an abelian scheme

`Langlands.AbelianScheme.pDivisibleGroup` constructs a `Langlands.PDivisibleGroup R p`
from an abelian scheme \(A\) over \(\operatorname{Spec}R\) and a prime \(p\).
Level \(n\) is the scheme-theoretic kernel \(A[p^n]\) of multiplication by
\(p^n\). For \(m \le n\), the inclusion goes from \(A[p^m]\) to \(A[p^n]\)
and the transfer goes from \(A[p^n]\) to \(A[p^m]\) by multiplication by
\(p^{n-m}\). This is the kernel tower described over a field in Waterhouse,
*Abelian varieties over finite fields*, §1.2, p. 524. The construction here
works over an arbitrary affine base.

Nonzero multiplication on \(A\) is finite, flat, and surjective by
`GroupScheme.multiplicationIsogeny`. The kernel pullback gives finiteness
and flatness of each level over the base. Local finite presentation
follows from that of the smooth structure map of \(A\).
The factorization \([p^n]=[p^m]\circ[p^{n-m}]\) identifies each transfer
as a base change of \([p^{n-m}]\) along \(A[p^m]\hookrightarrow A\).

On affine test schemes, the inclusions are injective on points and a
point of \(A[p^{m+n}]\) is killed by the transfer to \(A[p^m]\) precisely
when it factors through \(A[p^n]\). Pulling the transfer back along a
point of \(A[p^m]\) gives a finite, flat, surjective morphism of finite
presentation from an affine scheme. Its coordinate algebra gives a
faithfully flat cover of finite presentation carrying a lift of the point.
These facts give the required fppf short exact sequences.

Reference. W. C. Waterhouse, *Abelian varieties over finite fields*,
Ann. Sci. École Norm. Sup. (4) 2 (1969), 521–560, §1.2.
[Published article](https://www.numdam.org/articles/10.24033/asens.1183/)
