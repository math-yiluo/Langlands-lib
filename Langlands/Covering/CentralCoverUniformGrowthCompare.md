# Changes of growth exponent and level on a covering

`UniformGrowthFrechetSpace.weakenCLM` is the continuous linear inclusion from
exponent \(R\) and level \(L\) to exponent \(S \ge R\) and level \(M \le L\).
`toFun_weakenCLM` identifies its action on functions with the identity.

The proof uses the change of weights from
`Langlands.Automorphic.GroupSchemeUniformGrowthCompare`. The matrix height
bounds the source norm away from zero, so \(\|\pi(e)\|^{R-S}\) is bounded
uniformly in \(e\). At the larger exponent a weighted derivative equals
the original weighted derivative times this bounded function. The
archimedean-slice locality theorem identifies the unweighted derivative
at both exponents. The initial topology for all weighted derivatives then
gives continuity.
