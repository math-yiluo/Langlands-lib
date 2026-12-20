# Quadratic multiplication and compact Whittaker subgroups

`Langlands.Endoscopy.Tempered.BracketProductStatement` is a sufficient
condition for `WhittakerCoordinates` at a single level. It isolates an
algebraic step in the compact subgroup method for extracting a regular
coefficient, as used in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix D.4, pp. 188–189.
The motivation for working on the doubled lattice modulo the radical
comes from S. Varma, *On a result of Moeglin and Waldspurger in residual
characteristic 2*, Lemmas 5 and 6, PDF pp. 8–10. The particular formulation
in terms of two error subgroups is derived here.

Let \(e\) be a local chart from an additive topological group \(Y\) to a
topological group \(G\). In `QuadraticChart` the compact lattice used for
conjugation, \(M\), lies in the chart domain, and negation gives inversion
there. The product of \(e(m)\) and \(e(n)\), for \(m,n\in M\), has a
coordinate \(w\in M\) with
\[
 w=m+n+c(m,n)\pmod J .
\]
The biadditive map \(c\) is alternating. We assume \(J\subseteq S\),
\(c(M,M)\subseteq S\) and \(c(M,S)\subseteq J\). Compactness of \(M\)
is imposed separately in the statement.

Write \(b=2c\). For an open additive subgroup \(L\), suppose
\(L\subseteq 2M\) and \(S\subseteq 2L\). The multiplicative-valued
additive character \(\alpha\) is trivial on \(J\), and
\[
 \{m\mid \alpha(b(m,L))=1\}=L+Z .
\]
The additive map \(q\) preserves \(L\) and kills \(Z\).

Fix \(a\in G\), subgroups \(U,P\), and a character \(\chi\) of \(U\).
Write \(E(r)=a e(r)a^{-1}\). Each \(e(x)\) for \(x\in L\) must factor as
\(e(r)e(s)\) with \(r,s\in L\), \(E(r)\in U\) and \(E(s)\in P\).
On all such positive coordinates one assumes \(q(r)=r\) and
\(\chi(E(r))^{-1}=\alpha(r)\). On opposite coordinates one assumes
\(q(s)=0\) and \(\alpha(s)=1\).

The conclusion gives a compact open subgroup with the image, factorization,
deep character comparison and two conjugation congruences required by
`WhittakerCoordinates`. The hypotheses still require verification of the
product law, lattice duality and the two factors in a particular group.
