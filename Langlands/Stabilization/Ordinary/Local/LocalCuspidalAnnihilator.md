# Localizing the annihilator of cuspidal tests

`Langlands.Stabilization.Ordinary.Local.LocalCuspidalAnnihilatorStatement`
describes precisely what testing on a common kernel can detect at a single
semisimple invariant. It is a local linear consequence of matching and
the existence of clopen cutoffs.

Let \(A\) be an orbital family realized by `OrbitalSpace` over a locally
compact totally disconnected Hausdorff space \(Y\). Its regular indices
map to \(Y\) by \(p\). Fix \(c\in Y\). For a finite family of quotient
test maps \(C_j:A.Q\to B_j.Q\), write \(q_j\) for the invariant on the
indices of \(B_j\), with values in the same \(Y\). In the Levi application
these are the images of the Levi invariants in the ambient class space.

`ClassMatching` assumes that each map is given on a regular locus by
finite matching rows. Every source index in the support of the row for
\(k\) has invariant \(q_j(k)\). These target evaluations determine the
whole quotient, and they detect vanishing near \(c\) in the target.
Rows with empty support are allowed.

Let \(N=\bigcap_j\ker C_j\), and let \(V_A,V_j\) be the subspaces of
tests whose orbital evaluations vanish near \(c\), using \(p,q_j\)
respectively. The two assertions are

\[
 V_A+N=\bigcap_j C_j^{-1}V_j,\qquad
 V_A^\perp\cap N^\perp=\sum_j C_j^*(V_j^\perp).
\]

The annihilators here are algebraic. Thus a test with all its images
locally zero has the same germ as a member of \(N\). Every distribution
supported at \(c\) in the local dual that vanishes on \(N\) is a sum of
transposes of distributions local at the corresponding target fibers.
No finite dimension bound on the quotient test spaces is required.

## Application to the elliptic terms

Arthur, *A stable trace formula III*, §3, pp. 31 and 36, uses cuspidal
comparison to isolate elliptic unipotent coefficients. Proposition 10.3
in *On the transfer of distributions: weighted orbital integrals*,
pp. 102–104, gives the relevant comparison on cuspidal tests for regular
elliptic arguments. Taking the \(C_j\) to be all proper constant terms
gives the cuspidal subspace as \(N\), and the right hand side of the
dual identity consists of sums of induced local distributions.
Including stable projection gives the subspace of stably null cuspidal
tests and adds the image of the stable local dual to the sum.
The identification of these images with the appropriate parts of a
chosen distribution basis is a separate matter.
