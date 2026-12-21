# Separating germ coefficients on cuspidal tests

`Langlands.Stabilization.Ordinary.Local.EllipticGermCoordinatesStatement`
is a local deduction used to isolate elliptic unipotent terms as in
Arthur, *A stable trace formula III*, §3, printed pp. 31 and 36.

Fix a locally compact totally disconnected Hausdorff space of invariants
\(Y\), a point \(c\), and an orbital family \(A\) realized by `OrbitalSpace`
over \(p:A.\mathrm{Index}\to Y\). For finitely many quotient maps of tests
\(C_j:A.Q\to B_j.Q\) use invariants \(q_j\) on the target indices with
values in \(Y\). Each map has finite matching rows on a regular locus
that determines its target quotient and detects vanishing near \(c\).
The support of each row over \(k\) lies over \(q_j(k)\).

Write \(N=\bigcap_j\ker C_j\) and let \(D,D_j\) be the respective local
algebraic duals at \(c\), the annihilators of tests vanishing near that
fiber. Take a basis \((b_r)_{r\in J}\) of \(D\) indexed by a finite set.
Assume a subset \(U\) (`allowed`) satisfies
\[
 \sum_j C_j^*D_j = \operatorname{span}\{b_r : r\in U\}.
\]

* For any complex values \(u_r\) zero on \(U\), one test class \(f\in N\)
  satisfies \(b_r(f)=u_r\) for every \(r\).
* For any filter on \(X\) and \(g,h:X\to D\), the values of \(g,h\)
  eventually agree on each fixed \(f\in N\) if and only if for each
  \(r\notin U\) their \(r\)-th coordinates eventually agree. The initial
  neighborhood of agreement may depend on the test.

In the ordinary application the maps are proper constant terms, and
\(U\) indexes the induced part. The comparison tests the difference
between endoscopic and ordinary germs. In the stable application one can
include stable projection among the maps in the principal case, adding
the corresponding stable labels, and compare the germ to zero. The span
identity, the realization of the matching maps and the cuspidal comparison
in each application remain geometric inputs. In particular the deduction
does not extend the regular elliptic comparison in Arthur, *On the
transfer of distributions: weighted orbital integrals*, Proposition 10.3,
pp. 102–104, to other arguments.
