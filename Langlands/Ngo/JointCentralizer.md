# Contraction inside a common Lie centralizer

Let \(G\) have a split pinning \(p\) over an algebraically closed field \(k\).
Write \(T\) for the pinned torus and \(\nu\) for `p.positiveGm`. Take a Lie
algebra element \(t\) of height zero and an element \(n\) of height one,
using `principalGrade`. Thus \(t\) is in the full Lie algebra of \(T\), and
\(n\) may in particular be a sum of pinned root vectors for any subset of
the simple roots.

`Langlands.Ngo.JointCentralizerContractionStatement` asks that every
\(g\in P(\nu)(k)\) satisfying \(\operatorname{Ad}(g)t=t\) and
\(\operatorname{Ad}(g)n=n\) admit a polynomial path \(c\) with
\[
 c\in I_t(k[X])\cap I_n(k[X]),\qquad c(1)=g,\qquad c(0)=i(z)
 \quad\text{for some }z\in T(k).
\]
Here \(i\) is `p.inclusion`, \(P(\nu)\) is `Dynamic.parabolic p.positiveGm`,
and each \(I_y\) is the subgroup functor `Lie.elementCentralizer G y.toMul`.
The two stabilizer conditions hold over the entire polynomial ring. There
is no characteristic bound or regularity assumption in this statement.

## Origin of the formulation

This is a derived step for the component problem in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.3, Proposition 2.3.1 and
Corollary 2.3.2, p. 32. The pinned Lie element in §1.2, pp. 8–9,
corresponds to taking the full sum for \(n\). The contraction argument
also applies when some of its simple components vanish.

Indeed, `principalGrade_eq_weightSpace_positiveGm` in
`Langlands.Ngo.PrincipalHeightProof` gives the two weights \(0\) and
`p.positiveScale`. Consequently \(\nu(a)g\nu(a)^{-1}\) fixes both
vectors for invertible \(a\). Membership in \(P(\nu)\) gives an extension
across zero by `Dynamic.mem_parabolic`. Each stabilizer is closed by
`Lie.elementCentralizer_isClosedRepresentable`, so the extension remains
in both. Its value at zero centralizes \(\nu\) by
`Dynamic.HasLimit.mem_centralizer`, and `SplitPinning.centralizer_positiveGm`
identifies this centralizer with the image of \(T\). This module states
the path assertion and leaves its proof separate.
