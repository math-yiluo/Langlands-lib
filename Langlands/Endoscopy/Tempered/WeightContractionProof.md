# Interpolating the diagonal action

`Langlands.Endoscopy.Tempered.weightContraction` proves
`WeightContractionStatement`. The argument separates preservation of
the linear space from preservation of the matrix subring.

For any \(z\) and any function \(f:\mathbb Z\to F\), the private lemma
`interpolate` gives \(y\in Y\) with \(C(y)_{ij}=f(d_i-d_j)\,C(z)_{ij}\)
for all \(i,j\). The proof inducts on a finite set containing all
differences \(k=d_i-d_j\) on the support of \(C(z)\). To delete \(a\)
from the set, form \(w=gz-p^a z\); by the formula for the action of
\(g\), its entries of degree \(a\) vanish. Apply induction to \(w\) with
the multiplier \((f(k)-f(a))/(p^k-p^a)\), then add \(f(a)z\). For
\(k\ne a\) the denominator is nonzero because the integer powers of
\(p\) are distinct, and at \(k=a\) the last term suffices.

Independently, the private lemma `integral` shows that every multiplier
\(p^{n(k)}\) with \(n:\mathbb Z\to\mathbb N\) preserves \(M\). With
\(D_a\) the degree projector, the result on a matrix \(Z\) is
\[
  \sum_{a,b} p^{n(a-b)}D_a Z D_b
\]
over the finite set of axis weights. Each summand belongs to \(M\)
because \(M\) contains the projectors, is closed under products and is
stable under multiplication by \(p\).

For \(x\) use \(n(k)=\max(k-1,0)\). On the support of \(C(x)\) every
degree is positive, so the multiplier agrees there with the action of
\(g\) followed by division by \(p\); hence \(C(p^{-1}gx)\in M\). For
\(r\) use \(n(k)=\max(-k,0)\) and choose \(y\) by interpolation. Then
\(C(y)\) belongs to \(M\) and agrees with \(C(g^{-1}r)\), whose entries
are \(p^{-k}C(r)_{ij}\), in all nonpositive degrees \(k\). The desired
representative is \(u=g^{-1}r-y\): \(C(u-g^{-1}r)=-C(y)\in M\), and the
nonzero entries of \(C(u)\) lie in positive degrees.
