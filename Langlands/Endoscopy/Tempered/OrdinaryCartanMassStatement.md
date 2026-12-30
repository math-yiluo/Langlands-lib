# Centralizer masses for an ordinary product target

`Langlands.Endoscopy.Tempered.OrdinaryCartanMassStatement` concerns the
change of measures in the regular coefficients used in [AGIKMS,
Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3).
It is a derived comparison for the Library's compact subgroup and
self-dual measure conventions.

Work over a nonarchimedean local field of characteristic zero with
algebraic closure \(K\) and additive character \(\psi\). Let \(P,Q\)
be compatible kernels for an ordinary context from \(G\), with
quasi-split group also \(G\), to \(H\). Suppose the projections
\(H\to L,R\) give product coordinates on points over every test
scheme, and let \(e\) be their differential. The two connected
reductive factors have kernels \(A,B\) with convergent orbital
integrals. Assume product ambient Haar measure, the orthogonal sum
identity for the pairings in these coordinates and `CompactNormalized`
centralizer measures for all four kernels.

Fix a diagram relating \(y\) in the Lie algebra of \(H\) and \(x\)
in the Lie algebra of \(G\). Independently choose \(l,r\) stably
conjugate over \(K\) to the two components of \(e(y)\). Take regularity
witnesses at \(x,l,r\) and open exponential charts there, each defined
near zero in the ambient Lie algebra and satisfying `IsLieExponential`
on its source. Use the terms of `KernelRows.term` with arbitrary
coefficient parameters. Suppose their `FrameMass` identities hold in
the inclusions of the Cartan subspaces, with the corresponding
self-dual measures `P.dZ`, `A.dZ` and `B.dZ`. Write \(m,b_1,b_2\)
for the three masses. Thus each compares the stabilizer Haar mass of
small exponential images to the additive mass of the original compact
open sets. Then
\[
  m=b_1 b_2.
\]
This identity concerns the local changes of measure. It does not
assert existence of the charts or of the frame mass identities.
