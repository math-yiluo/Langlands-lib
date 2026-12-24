# Paired intertwiners at a regular point

`PairedNormalizationStatement` relates Waldspurger's prescription for the
weight in *La formule des traces locale tordue*, §2.7, to Arthur's
*Canonical normalization of weighted characters and a transfer conjecture*,
§2, pp. 4–5, in particular (2.4). It gives the comparison on a compact
type before the test operator is applied.

Let \(a\) be a subspace in the Euclidean root model, \(R\) a finite set of
vectors and \(A\subseteq R\). In the application \(A\) indexes reduced roots
positive for the chamber opposite to the inducing parabolic. Use the real
coordinates \(x\) of an imaginary spectral parameter \(ix\) as in
`AxisContinuation`. For a chamber \(S\) and displacement \(\Lambda\), write
\[
 R_S(\Lambda)=\prod_{\alpha\in A\cap S}
 r_\alpha\big(i(x+\Lambda)(\alpha|_a)\big),\qquad
 D_S(\Lambda)= R_S(\Lambda) S_S(\Lambda),
\]
where \(\alpha|_a\) is `restrictedRoot` and \(S_S\) denotes the same
`rootProduct` with the opposite factors \(s\), in the original coordinates.
Assume \(x\) lies in `regularAxis`, so all individual factors are analytic
and nonzero at the base point. Take unitary maps \(N_S(y):H\to K_S\)
from a finite dimensional complex Hilbert space to the chamber pictures.
Assume both directions of each map are real analytic in operator norm at
\(y=x\), and `RankOneTransitions` holds, so the changes of picture between
adjacent chambers depend only on the corresponding root coordinate.

The unnormalized pair `forward`, `backward` is
\[
 J_S(\Lambda)=R_S(\Lambda)N_S(x+\Lambda),\qquad
 J'_S(\Lambda)=S_S(\Lambda)N_S(x+\Lambda)^{-1}.
\]
It satisfies `RegularWeight.RegularData`. Its chamber equals
`OperatorNormalization.regularBlock` with both outer maps the identity,
namely
\[
 D_S(0)D_S(\Lambda/2)^{-1}
 R_S(0)^{-1}R_S(\Lambda)N_S(x)^{-1}N_S(x+\Lambda).
\]
Consequently the weights given by `RegularWeight.weight` and
`OperatorNormalization.limitOp` are equal. Here \(D_S^{-1}\) is the
µ-factor. The half displacement enters only there. The equality is an
identity of the given formulas, using totalized scalar inverses away from
the regular germ. With the root set and Levi space hypotheses, the
convergence assertion for the germ is that of `RegularWeightStatement`.
This comparison uses the same root and volume data on both sides, as for
the identity twist. It does not identify normalizing factors for a
particular group or assert continuation through singular base parameters.
