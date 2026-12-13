# Changing the twisted trace while fixing the singular restriction

`Lattice.cut_test` takes any Schwartz–Bruhat test \(f\) and produces a
test agreeing with it at every singular point and having twisted trace
different from one. Here singularity means vanishing of the polynomial
\(F=\texttt{detect}\) from [Resultant](Resultant.md). The representation
is irreducible and admissible, and the endomorphism \(A\) intertwines
\(\rho\) with \(\rho\circ\theta\).

## Cutting the test

By smoothness, a nonzero vector is fixed by some open subgroup. Thus at a
sufficiently large fixed level \(d\ge3\) the principal average is nonzero.
Independently, choose \(r_0\) so that \(f\) is invariant under left
translation by \(K_{r_0}\). For \(r\ge r_0\), `tube` keeps the value of
\(f\) on precisely those cosets \(K_r g\) meeting the singular locus and
sets the test equal to zero elsewhere. The resulting \(\varphi\) is left
\(K_r\)-invariant with support inside the compact support of \(f\).

The Cartan vector is locally constant, so a uniform bound \(R\) applies on
this compact set. There is also a uniform bound \(F_0\) on the absolute
values of all these tests. On the support of \(\varphi\) one has
\(v(F(g))\le v(\pi)^{s+r}\) with \(s\) independent of \(r\). Indeed, an
element \(ug\) of the same coset has \(F(ug)=0\), and the entry differences
of the two matrices and of their conjugate transposes have level at least
\(r-R\). Apply `polynomial_estimate`.

## Estimating the finite sum

Set \(r=N^2\), \(m=\texttt{distCoeff}(n,R)N\), and
\(e=1+R+m+2n(R+m)\). For a vertex \(x\) in the box of radius \(nr\), let
\(S_x\) be the nonzero set of
\(\varphi(g)\operatorname{tr}(Q_x\rho(g)A)\). It is compact by local
constancy of matrix coefficients. On this set [Displacement](Displacement.md)
applies, and [Growth](Growth.md) gives an absolute bound
\(F_0 C B^{2m+3}\) on the integrand. Fix an additive Haar measure \(\nu\)
on matrices. A single chart comparison constant \(l\) works for all these
sets because they lie in the support of \(f\).

Use the weight \(w\), degree bound \(D_0\), and exponent \(b\) from
[Resultant](Resultant.md). Whenever \(b<s+r-2h(w+D_0)\), its multiplicity
bound allows [Packing](Packing.md) with \(2^h\) translates and scaling
factor \(p^e\). Summing over the disjoint types in the box gives
\[
 2^h p^e\sum_x\nu(S_x)\le (2nr+1)^n D_0\nu(K).
\]
Consequently [FiniteTrace](FiniteTrace.md) and the triangle inequality give
\[
 2^h p^e |\operatorname{tr}(\rho(\varphi)A)|
 \le F_0 C l D_0\nu(K) B^{2m+3}(2nr+1)^n.
\]

`choose_levels` makes the right side strictly less than \(2^h p^e\).
For \(N\ge1\), bound \((2nN^2+1)^n\) by
\((2n+1)^n(4^n)^N\). Both \(m\) and \(e\) are affine in \(N\), and
\(p>0\). Choosing a large integer \(L\) and setting \(h=LN\) absorbs
the fixed factors and exponential growth. The quadratic \(r=N^2\) can
then meet the multiplicity constraint and the lower bound \(r_0\). Assuming
that the trace equals one contradicts the strict inequality.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
