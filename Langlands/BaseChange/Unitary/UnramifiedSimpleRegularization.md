# The regularized simple functional

This module constructs a simple intertwiner from the hypotheses in `SimpleStep`. It uses the simple-cell integral on sections vanishing at the identity, the two Iwasawa properties, the root ball, modulus and decomposition statements, and a level representative of the specified simple reflection. The starting point is the standard integral of Casselman, *The unramified principal series of p-adic groups I. The spherical function*, §3, Theorem 3.1 and Lemma 3.2, printed pp. 397–399. The following regularization gives an operator even at singular parameters.

Writing \(N,D\) for the rank-one numerator and denominator, \(s\) for the representative and \(\phi_\chi\) for the normalized spherical vector, `SimpleStep.regular` is the linear form
\[
 N f(1) + D\int_{V_s} (f-f(1)\phi_\chi)(s^{-1}x)\,dx .
\]
The subtracted section is zero at the identity. Its restriction to the compact level is locally constant by smoothness. Thus the simple-cell hypothesis gives absolute integrability and a Laurent expansion whenever the input has constant compact restriction across parameters. The resulting functional is linear by integral additivity and scalar compatibility. The factors \(N,D\) are Laurent by the explicit formulas. On spherical input the remainder vanishes by Iwasawa uniqueness. In the convergence cone `BallSummation.at_one` supplies the subtracted contribution, so the form equals the cleared integral there.

For covariance the proof decomposes a unipotent element into a kernel element and a simple root group element. The former can be moved to the far left under the integral, where it acts trivially. Right invariance of Haar measure absorbs the latter. For a torus element, change variables by conjugation and combine the Haar modulus with the half modulus using the simple modulus hypothesis. These computations give covariance in the convergence cone. Extend the given section with constant compact restriction. Both the translated form and the desired scalar multiple vary as Laurent expressions by `FlatLaurent.translate`, hence agree everywhere by `Laurent.extend`.

Evaluating the form on all right translates produces a smooth function with the requisite covariance. It inherits an open stabilizer from the input. Equality on the compact level proves linearity and intertwining of the resulting operator.

Source `casselman-1980-unramified-principal-series-spherical-function`, SHA-256 `60da50f9b423c9dec869196e01eefaf3c1745522795bdb0f0e3042db48c21cc1`.
