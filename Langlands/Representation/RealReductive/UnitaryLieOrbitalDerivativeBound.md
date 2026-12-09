# Regular Lie orbital derivative bounds

`HasUnitaryLieAngleDerivativeBound` asks for smoothness at the angles in
a fixed norm ball with positive within-factor gaps, and one bound
\(C\delta^{-N}\) for the operator norm of the indicated real derivative.
Here \(0<\delta\leq 1\) is any common lower bound for the gaps.

`hasUnitaryLieAngleDerivativeBound_integral` establishes this property
for the integral of a smooth compactly supported ambient matrix test
against Haar measure on the product unitary group. The result uses the
group integral of the test after conjugation of the imaginary diagonal.
For order \(j\) in rank \(n\), it permits
\(N=n(2j+2\dim_{\mathbb R} A)\), where \(A\) is the ambient product
matrix algebra.

Around an angle vector in a ball of radius \(r\), the gaps stay at
least \(\delta/2\) and its neighbors have norm at most \(r+1\).
The compact support of the test and the conjugator bound then confine
the integral to a single compact matrix ball of radius
\(R=Q\delta^{-n}\), where \(Q\) is independent of the angles and of
\(\delta\). On that compact group subset the iterated derivatives of the
pullbacks are jointly continuous in the group element and the angles.
The smooth compact family theorem gives smoothness and differentiation
under the integral sign.

For each fixed group element, angular conjugation is linear and its
operator norm on the ball is bounded by a constant times \(R^2\).
The test has globally bounded derivatives, so its conjugation pullback
has derivative of order \(j\) bounded by a constant times \(R^{2j}\).
The Haar mass estimate contributes \(R^{2\dim_{\mathbb R} A}\).
This argument gives a preliminary estimate of the kind used in the
proof of the Cartan derivative bounds. [Harish-Chandra, *Fourier
Transforms on a Semisimple Lie Algebra I*, Lemma 9, pp. 206–207](https://doi.org/10.2307/2372680)
