# Smooth tests on the real elliptic torus and rapid decay

This is a Fourier characterization of the test space in `RealSheets` for
the real norm-one model in T. Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Example 3.37, pp. 74–75. It is derived from the
circle coordinates of `RealCircle`, the character classification in
`RealWeights`, and the finite torus Fourier theorems.

Write $\theta_n$ for `realWeight d n`, identifying a function from the
one-element set to the integers with an integer. `RapidRealCoefficients c`
means that
$$
  \sum_n |n|^k |c(\theta_n)| < \infty
  \qquad (k=0,1,2,\ldots).
$$
The zeroth moment includes the constant term. For Haar measure $dt$ of
volume $V$, `realCharacterSeries dt c` is
$$
  g(z)=\sum_n \frac{c(\theta_n)}{V}\,\overline{\theta_n(z)}.
$$
When $c$ is rapid, the series is a smooth test and
$\int g(z)\theta(z)\,dt(z)=c(\theta)$ for every continuous complex
character. When $c(\theta^{-1})=c(\theta)$, reindexing by $n\mapsto -n$
shows that $g(z^{-1})=g(z)$.

The proof of smoothness realizes the series as `torusSynthesis` for
counting measure with frequencies $-n$. The absolute moments give the
integrability hypotheses. Orthogonality in `torusFourierCoeff_tsum`
recovers the coefficients, since the pushforward of $dt$ to the circle
has the same total mass. Conversely, the $k$th angular derivative of a
smooth test is smooth and has absolutely summable Fourier coefficients.
The derivative formula gives exactly the $k$th absolute moment of the
original coefficients. Finally `eq_of_characterIntegral_eq` identifies a
continuous function with the series of its coefficients when they are
rapid. Thus `mem_torusTests_iff_rapidRealCoefficients` characterizes smooth
tests among continuous functions.
