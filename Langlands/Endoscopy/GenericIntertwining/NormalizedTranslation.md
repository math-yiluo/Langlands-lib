# Translation of the normalized operator

The exceptional identity in AGIKMS v3, Theorem 1.8.1(1), places the source Whittaker functional on the model conjugated by \(\epsilon\). Lemma 2.1.8 gives the residual representative. Section 2.3 treats representatives in the identity component. This module identifies the operator obtained by returning from the conjugated model with the normalized operator defined directly on the original model. The argument uses the compatibility with conjugation of the same-Levi operators that enters the calculation in §A.6.

The general conjugation square and the `FiberValue` argument allow disconnected groups. The later `CompactModel` specialization assumes a connected reductive group scheme by `level.reductive`. Its lifts and conjugator share that ambient group. In the full even orthogonal case only the residual product of the two determinant-minus-one elements lies in the special orthogonal group. Applying the connected calculation there requires a separate transfer of induced models and operators.

Let \(\epsilon\) carry the parabolic decomposition \(D\) to \(F\), let \(w\) carry the Levi of \(D\) to that of \(E\), and set \(b=w\epsilon^{-1}\) using the given representatives. Write \(P=w^{-1}Ew\) and \(P'=b^{-1}Eb\). For same-Levi families \(R\) at \(\pi\) and \(R'\) at \(\epsilon\pi\), `Conjugator.Square` is the single identity

\[
  L(\epsilon) R_{P|D}(\pi)= R'_{P'|F}(\epsilon\pi)L(\epsilon).
\]

`Conjugator.square_of_conjugates` specializes `SameLeviFamily.Conjugates` to these two transports. Given the square, `translate_normalizedOperator` evaluates the translated residual operator at \(g\). The target identification has trivial central discrepancy. The square replaces the residual same-Levi operator applied to the translated input by the translated output of the original same-Levi operator. Its argument is \(\epsilon^{-1}b^{-1}g=w^{-1}g\), which proves equality with `w.normalizedOperator` for the same scalar \(\kappa\).

`FiberValue.reindex_normalized` transports the operator formula along equality of inducing representations. `PositiveStep.Specialization.original_normalized` uses it at a line through the trivial character. For a self-lift \(u\) of \(D\), `Specialization.exceptional_normalized` applies `original_equation` of `PositiveExceptional` to the residual chain, identifies the untwisted action with \(\epsilon\pi\), then uses `FiberValue.exceptional_normalized`. With source and target functionals \(\Omega,\Omega'\) on the reindexed residual models, the result is

\[
 (\epsilon.\mathrm{target}\,\Omega')\bigl(u.\mathrm{normalizedOperator}(\pi,R,\kappa(0)) f\bigr)
 = \Omega(L(\epsilon) f).
\]

The family \(R\) on the original model is independently specified. Its square with the reindexed residual family at zero is an input. The scalar is the value at zero of the correction in the residual normalization data. Applying the identity with a separately specified correction requires identifying that value. The analytic continuation, normalization, maximal chain and local factor hypotheses of `original_equation` remain in force.
