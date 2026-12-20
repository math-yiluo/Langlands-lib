# Compact Whittaker coordinates from quadratic multiplication

`Langlands.Endoscopy.Tempered.bracketProduct` proves
[`BracketProductStatement`](BracketProductStatement.md) by constructing
[`WhittakerCoordinates`](WhittakerFiltrationStatement.md) at one level.
The argument uses the product estimate in `QuadraticChart` and the given
lattice, duality and factorization hypotheses.

## The compact open subgroup

Write \(E(x)=a e(x)a^{-1}\). The bounds give
\(J\subseteq S\subseteq 2L\subseteq L\subseteq 2M\subseteq M\).
For \(x,y\in L\), the product \(e(x)e(y)\) has a coordinate equal to
\(x+y+c(x,y)\) modulo \(J\). Since \(c(x,y)\in S\), this coordinate
lies in \(L\). Negation gives inversion, and multiplying \(e(0)\) by
its inverse puts the identity in \(e(L)\).

The open additive subgroup \(L\) is closed and contained in the compact
set \(M\), so it is compact. The chart restricts to a homeomorphism on
its open source containing \(L\). Thus \(e(L)\) is compact and open, as
is its conjugate \(K=E(L)\). Applying conjugation to the assumed
factorization of \(e(x)\) gives \(K=(K\cap U)(K\cap P)\).

## Conjugation and the commutator

Polarizing \(c(x,x)=0\) gives skew symmetry of \(c\), hence also of
\(b=2c\). Given \(m\in M\) and \(x\in L\), take \(w\in M\) representing
\(e(m)e(x)\). Since \(w-m-x\in S\) and \(c(M,S)\subseteq J\), we have
\(c(m,w)\equiv c(m,x)\pmod J\). Multiplication by \(e(-m)\) gives a
coordinate \(y\in M\) of the conjugate satisfying
\[
 y\equiv w-m+c(m,w)\equiv x+b(m,x)\pmod J .
\]
Now \(y-x\in S\), so \(y\in L\) and \(c(x,y)=c(x,y-x)\in J\).
Multiplication by \(e(-x)\) gives a coordinate \(v\) of the commutator
with
\[
 v\equiv y-x+c(x,y)\equiv b(m,x)\pmod J .
\]
Consequently \(v\in S\subseteq 2L\), giving the required deep condition
with zero error in \(Z\).

## The character on deep elements

Take \(x\in L\cap(2L+Z)\) and any factorization \(E(x)=up\) with
\(u\in K\cap U\) and \(p\in K\cap P\). Write \(u=E(r)\) and
\(p=E(s)\) for \(r,s\in L\). Cancelling conjugation and using injectivity
of the chart on \(M\) identifies \(x\) with the product coordinate, so
\(x\equiv r+s+c(r,s)\pmod J\). In particular \(x-r-s\in S\).

Write \(x=2l+z\) and \(x-r-s=2k\) with \(k,l\in L\) and \(z\in Z\).
Since \(q(r)=r\) and \(q(s)=q(z)=0\), we obtain \(r=2t\) for
\(t=q(l)-q(k)\in L\). Thus \(c(r,s)=b(t,s)\), on which \(\alpha\)
is trivial by the duality hypothesis. Triviality on \(J\) and the
opposite coordinate \(s\) now gives
\[
 \alpha(x)=\alpha(r)\alpha(s)\alpha(c(r,s))=\alpha(r)=\chi(u)^{-1}.
\]
The argument uses neither uniqueness of the factorization nor division
by two on \(L\).
