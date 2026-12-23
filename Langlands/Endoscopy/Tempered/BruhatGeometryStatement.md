# Bruhat cells and the stabilizer test for Whittaker heredity

The proof of AGIKMS, Theorem D.2.1, uses heredity to find the generic
constituent in a normalized induction. `BruhatGeometryStatement` reduces
the geometric input to `Whittaker.BruhatHeredityStatement` to a finite
double coset cover, an open cell, and character tests on representatives.
This is an auxiliary group-theoretic reduction.

Let \(G\) be a Hausdorff, locally compact, totally disconnected,
σ-compact nonarchimedean group. Write \(P=MN\) for the parabolic
decomposition `D`, with projection \(q\) to \(M\) and positive half
modulus `D.half`. Assume \(P\) and \(U\) are closed. A
`BruhatCover P U B Z W` consists of the following properties.

* \(B\le P\) and each element of \(B\) is a product \(zu\) with
  \(z\in Z\) and \(u\in U\).
* Each \(n\in W\) satisfies \(nZn^{-1}\subseteq P\).
* \(B\backslash G/B\) is finite and \(W\) meets each double coset.

If \(PwU\) is open, the \(P,U\) double cosets admit a finite ordering
starting with \(PwU\), with every initial union open. Each multiplication
map \((p,u)\mapsto pxu\) for the chosen representatives is open onto its
image with the subspace topology.

Now fix characters \(\chi\) on \(U\) and \(\psi\) on a subgroup \(V\le M\).
Assume each compact subset of \(U\) lies in a compact subgroup. For
\(pw=wu\), require that \(q(p)\in V\) and \(\psi(q(p))=\chi(u)\), and
that all of \(V\) occurs this way. For each \(n\in W\) outside the
open cell require some \(u\in U\) with \(\chi(u)\ne 1\) and
\(nun^{-1}\in N\). Then `Whittaker.HeredityGeometry` holds with the
actual projection and half modulus. The choice of the open cell and
these character tests still depend on the group and the Whittaker datum.
