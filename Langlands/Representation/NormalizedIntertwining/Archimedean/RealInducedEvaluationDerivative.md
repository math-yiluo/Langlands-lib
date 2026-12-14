# Differentiating a real induced tensor at the identity

`RealInducedEvaluationDerivativeStatement` gives the parabolic infinitesimal action after evaluating the induced factor at the compact identity. This is a calculation for the coefficient relation used in the tensor translation of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7, pp. 630–631, equation (12).

For an upper block matrix $a$ with diagonal blocks $a_i$, `realLeviDerivative` is the sum of the factor actions of $a_i$ and the scalar
$$\sum_i \operatorname{tr}(a_i)(s_i+\rho_i),$$
where $\rho_i$ is `blockHalfExponent B.size i`. `realTensorCoefficientDerivative` adds the action of the entire matrix $a$ on the tensor factor.

The proof verifies that applying a single block derivative preserves the span of products of compact-finite functions by its formula on a pure product. `realInducedEvaluation_lie` uses the parabolic slice derivative and differentiates the inducing character, with local degree one for the real field. Finally `realInducedEvaluationDerivative` checks the tensor formula on pure tensors by the tensor Lie action and extends it by addition.
