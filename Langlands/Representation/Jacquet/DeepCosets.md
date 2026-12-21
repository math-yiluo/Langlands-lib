# Right cosets in a compactly averaged central translate

`Langlands.Jacquet.DeepLevel.DeepCosetsStatement` gives a finite expansion
for the explicit tests of `Langlands.Representation.Jacquet.DeepTranslate`.
It is a consequence sought from the elementary right translation and
integration formulas `Hecke.Homomorphism.rightRepresentation_apply` and
`Hecke.Homomorphism.rightModule_integral`. It is independent of the
character comparison.

Use the group, measure and level data \(G,H,\mu,\nu,\iota,N,\delta,a,f,K\)
of `DeepLevel`. Suppose additionally that \(J=\iota^{-1}K\) is compact.
For a compact open subgroup \(K\), write \(E_K(x)\) for `coset μ K hK x`.
This is the density of normalized Haar measure on \(K\) pushed forward by
right translation by \(x\), with respect to \(\mu\). At \(y\) the density is
\[
  \operatorname{haarScale}(x)\,\mu(K)^{-1} 1_K(yx^{-1}).
\]
The same convention with \(\nu\) defines \(E_J(h)\) on \(H\). It keeps
the right translation factor for a general left Haar measure.

The statement asks for a finite set \(S\) in the nonzero locus of \(f\)
and coefficients \(c:H\to\mathbb C\) such that
\[
  f=\sum_{h\in S} c(h) E_J(h),\qquad
  L.\mathrm{lift}(\mu,\nu,n)=
  \sum_{h\in S} c(h)\,\delta(a^n h)\, E_K(\iota(a^n h))
  \quad(n\geq 0).
\]
The last weighted density is `imageCoset`. The same coefficients work at
every depth because \(a\) is central, the weight is trivial on \(J\), and
the right action averages against \(K\) on the left. This expansion lets
one compare orbits separately on the cosets meeting the support.
