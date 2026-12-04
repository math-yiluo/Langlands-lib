# Detecting nonunitary exponents on the omitted root rays

## Statement

Fix a standard parabolic family of \(G\) over the number field \(F\) and a standard index \(J\), with parabolic \(P=P_J\), split component \(A_0=A_J\) of its Levi, and the simple relative roots \(R\) omitted from \(J\) (`relativeSimpleRoots`). For \(z\in A_0(\mathbb A)\) write \(\log z\) for its real character logarithm (`characterLog`) and \(x_P(z)\) for its image in \(P(\mathbb A)\).

`SiegelExponentRayDetectionStatement` takes points \(b_\alpha\), \(\alpha\in R\), of the positive (intrinsic) subgroup of \(A_0(\mathbb A)\) such that

1. \(\log b_\alpha\) is nonzero at the restriction of \(\alpha\) to \(A_0\), and
2. \(\log b_\alpha\) vanishes at the restriction of every other \(\beta\in R\).

For every complex character parameter \(\lambda\) of \(P\) such that

1. \(|\lambda(z)|=1\) for every point \(z\) of the positive split component of \(G\) itself (the top index), lifted into \(P(\mathbb A)\) by `splitLift`,
2. \(|\lambda(x_P(b_\alpha))|\le 1\) for every \(\alpha\in R\), and
3. the real part of \(\lambda\) (`parameterRealPart`) is nonzero,

it concludes that \(|\lambda(x_P(b_\alpha))|<1\) for some \(\alpha\in R\). Here \(|\lambda(x)|\) is the norm of the character power `parameterPower`.

## Proof

`siegelExponentRayDetection` argues by contradiction and assumes \(|\lambda(x_P(b_\alpha))|=1\) for every \(\alpha\). Let \(L\) be the linear form on the real character dual of \(A_0\) obtained by pairing with the real part of \(\lambda\) after the dual map induced by \(A_0\to P\). Then \(|\lambda(x_P(z))|=\exp L(\log z)\), so \(L(\log b_\alpha)=0\) for all \(\alpha\).

By nondegeneracy of the real character pairing (`realParameterPairing_eq_zero_iff`), it suffices to show that the real part of \(\lambda\) pairs to zero with every real character logarithm \(H\) of \(P\). The positive-parameter theorem `eisensteinPositiveParameters` writes \(H\) as the logarithm of the image of a point \(z\) of the positive subgroup of \(A_0(\mathbb A)\). Put \(l=\log z\) and
\[
 y = l-\sum_{\alpha\in R} \frac{l(\alpha)}{\log b_\alpha(\alpha)}\,\log b_\alpha .
\]
By the two hypotheses on the \(b_\alpha\), \(y\) vanishes at every omitted root. The roots of \(J\) restrict to zero on the split component (`selectedRoot_restrict_splitComponent_eq_zero`), so \(y\) vanishes at every simple root. Surjectivity of the positive logarithm (`exists_characterLog_eq`) realizes \(y\) as the logarithm of a positive point \(z'\). Its image \(t\) in the maximal split torus has trivial values at all simple roots, so `positiveTorusSplitComponent` identifies \(x_P(z')\) with the lift of a point of the positive split component of \(G\). The first hypothesis on \(\lambda\) gives \(L(y)=0\), hence \(L(l)=0\) by linearity. Therefore the real part of \(\lambda\) pairs to zero with \(H\), contradicting the third hypothesis.

## Source

This is the linear algebra for obtaining a direction of strict decay from a nonunitary exponent of a constant term in the estimate of the weak constant-term error. Delorme uses the nonunitary exponents of the weighted test in the proof of Lemma 7.2, journal p. 27. The separate assertion about testing a parameter on chosen positive points packages that argument in terms of actual adelic character logarithms. [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
