# The local coefficient under smooth induction in stages

AGIKMS v3 §2.3, p. 42, identifies the coefficient for a step in a Levi subgroup with the inner coefficient. This module derives the comparison from the outer Jacquet integral. Here the operators use the convention of §1.7 on inverted sections and the smooth realization of `ParabolicPair.levelSection`. Write $P$ for the outer pair and $Q,S$ for the two pairs in $M_P$.

The source level at $g$ takes $F$ to $m\mapsto F(gm)$. `WeylLift.targetLevel` does the same on the ambient output. It uses `ambient_parameter` to pass to the split exponent obtained by first transporting the inner parameter. `kernel_quotientEquiv` evaluates both kernels at each inner representative $y$. Both give $F(gmy^{-1}w)$. Under the explicit measure-preserving hypothesis on `quotientEquiv` and realization of both absolute integrals, changing variables therefore gives

$$
 \operatorname{level}_g(TF)=J(\operatorname{level}_g F)
$$

as smooth sections, where $T$ and $J$ are respectively the ambient and inner operators. This proves `level_eq` directly on sections.

`OuterJacquet` requires absolute convergence and the prescribed value on every section, with inner functional applied to the level at $n^{-1}w_P$ and multiplied by the inverse character. For the same outer cell on the two sides, `coefficient_of_level` moves the coefficient into the scalar integral, applies `level_eq`, and then uses the inner identity $C\omega'(Jf)=\omega(f)$. The resulting identity $C\Omega'(TF)=\Omega(F)$ supplies a single letter of `SmoothModel.Reduction` by `reduction_of_level`. The hypotheses allow the inner Jacquet functionals to have been continued. The existence and identification of the outer integrals are separate from this calculation.
