# Continuing a product of same-Levi operators

`Langlands.Endoscopy.GenericIntertwining.SameLeviProductContinuationStatement`
isolates the analytic passage from identities on open regions of convergence
to an identity of meromorphic families. It is a derived lemma for the p-adic
application of AGIKMS, arXiv:2410.13504v3, Proposition 1.7.2, §1.7 and
Appendix A.6, pp. 151–156. On the source side of that argument one compares
operators among parabolics with a common Levi. For a step in a gallery,
`PadicSourceGalleryStatement` uses the unnormalized product on a dense open
set of parameters. The archimedean setting is separate.

Let \(G\) be a locally compact nonarchimedean group, \(M,K\) subgroups,
and \(S\) a set of parabolic decompositions with Levi \(M\). Fix \(P,Q,R\)
in \(S\). For a complex normed space \(X\), let \(\sigma_z\), \(z\in X\),
be representations of \(M\) on the same complex vector space \(V\).
Write \(J_z(P,Q)\) for the operator from sections at \(P\) to sections
at \(Q\). Suppose the family on \(S\) satisfies
[`SameLeviFamily.MeromorphicOn`](SameLeviContinuation.md) relative to \(K\).
In particular each ordered pair has a denominator independent of the
flat input section. Assume every section at \(P\) extends to a family
constant on \(K\) as the parameter varies, and \(G=R.P\,K\), where \(R.P\)
is the parabolic subgroup of the decomposition \(R\).

For each such flat family \(f\), each \(k\in K\), and each algebraic
linear functional \(\ell\) on \(V\), suppose there is a nonempty open
subset of \(X\) on which

\[
  \ell((J_z(P,R)f_z)(k))
    = \ell((J_z(Q,R)J_z(P,Q)f_z)(k)).
\]

The open set may depend on all three tests. Then there is **one dense
open subset** of \(X\) on which \(J_z(P,R)=J_z(Q,R)J_z(P,Q)\) on all
sections. This set may depend on the triple of parabolics. The statement
assumes meromorphy and the open-set comparisons. Applications must justify
those comparisons, including the integral and measure identities they use.
