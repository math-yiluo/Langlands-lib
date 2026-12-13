# The parabolic chamber and its half-sum on the split part

This module compares the Cartan and parabolic shifts in the translation of Jacquet weights in Wallach, *Real Reductive Groups I*, §6.8.1. It uses the chamber through the regular parabolic element as in `JacquetModuleSplitCartan` and the nilradical trace calculation of `ParabolicRootComparison`.

Suppose a split complex Cartan contains the regular parabolic element $H_0$. The kernel of $\operatorname{ad} H_0$ is the complex Levi algebra, which commutes with the split part. Thus each complexified split vector commutes with the Cartan and belongs to it by the zero weight space property.

Choose a real regular $Y$ in the Cartan such that the roots positive on $Y$ have nonnegative real part at $H_0$. By pairing a root with its negative, every root with strictly positive real part at $H_0$ is positive on $Y$. The corresponding root vectors span the complex nilradical, by `complexNilradical_eq_span_positive`. This gives the inclusion `nilradical_le_positive`.

The extra positive roots at $Y$ have zero evaluation at $H_0$ since its adjoint eigenvalues are real. Their vectors therefore commute with the complexified split part. Evaluating the positive half-sum at a split element $D$ leaves just half the sum of eigenvalues on the nilradical. The trace formula `two_mul_leviEvaluationShift_zero_eq_trace` identifies this with the parabolic half-sum, proving `rho_split`.
