# Lifting fixed points through a product of subgroups

`FixedProductLiftingStatement` concerns a finite group \(\Theta\) acting by
automorphisms on a group \(M\) and preserving two subgroups \(A\) and \(B\).
Suppose \(D=A\cap B\) is abelian and the \(|\Theta|\)-th power map on \(D\) is
bijective. If \(a\in A\) and \(b\in B\) have fixed product, there are fixed
\(a'\in A\) and \(b'\in B\) with \(a'b'=ab\).

The lemma is a group-theoretic consequence of the finite cocycle identity. It
applies to a product of the root-depth terms of a single restriction ray in the
fixed-point comparison of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Proposition 12.8.5, printed pp. 462–463 (PDF pp. 493–494). The power
hypothesis encodes the prime-to-residue-characteristic division used in that
application.

The proof `fixedProductLifting` puts
\(\delta(s)=a^{-1}s(a)=b s(b)^{-1}\) in \(D\), where the equality follows
from fixedness of \(ab\). It checks
\(\delta(st)=\delta(s)s(\delta(t))\) in \(D\).
For the product \(N\) of all \(\delta(t)\), reindexing by left
multiplication by \(s\) gives \(N=\delta(s)^{|\Theta|}s(N)\).
The unique \(|\Theta|\)-th root \(k\) of \(N\) in \(D\) then satisfies
\(\delta(s)s(k)=k\). Therefore \(ak\) is fixed. The second factor
\(k^{-1}b\) is fixed by cancellation, since their product is \(ab\).
