# Evaluation covariance along the Harris split subgroup

`HarrisSplitCovarianceStatement` expresses the differentiation of an inducing
covariance law along the split subgroup in the actual Harris real points. It
assumes the differentiated orbit formula on a complex vector space mapped into
a normed model, together with a continuous linear evaluation from that model.
The evaluation of a split orbit is assumed to transform by a fixed exponential
of exponent `h` and the relative rank-one twist of parameter `s`. The resulting
Witt split Lie direction acts on the evaluation by `h + s`.

This is the infinitesimal form of exponential twisting in the basic induction
of Clozel–Delorme, [*Le théorème de Paley-Wiener invariant pour les groupes de
Lie réductifs. II*](https://numdam.org/articles/10.24033/asens.1602/), printed
pp. 193–195. The actual group normalization comes from
`harrisRealSplitPoint_twist` and `harrisRealSplitGenerator_complex`.

The proof composes the assumed orbit derivative with real-linear evaluation.
The twist formula and the exponential addition law then express the evaluated
orbit as `exp(t * (h + s))` times a fixed vector. Its derivative at zero follows
by the complex exponential chain rule and scalar multiplication by that vector.
Uniqueness of the derivative gives the eigenvalue, and complexification of the
real generator identifies the Lie direction in the conclusion.
