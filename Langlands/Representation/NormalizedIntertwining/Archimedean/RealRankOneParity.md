# Gamma regularization of the real rank-one chart with fixed parity

The scalar normalization of the real intertwining operator uses local factors of the inducing characters. For the real elementary integral, `parityRegularizer ε u` is the reciprocal of \(\Gamma((u+\varepsilon)/2)\), where \(u\) is the character exponent difference and \(\varepsilon\) is the parity. The module proves that this factor regularizes the sine-power transform of a trigonometric polynomial with that parity. [Mœglin–Waldspurger, §I.1, p. 607](https://www.numdam.org/articles/10.24033/asens.1595/)

In the cotangent coordinate, a Fourier mode of absolute degree \(m\) gives a binomial of degree \(m\) times \((1+y^2)^{-(u+m+1)/2}\). Its odd moments vanish. For the moment of degree \(2j\), the Gamma evaluation uses the argument \((u+m)/2-j\). This argument is \((u+(m\bmod 2))/2+\lfloor m/2\rfloor-j\). The Gamma recurrence makes the ratio at these two arguments a polynomial. The remaining reciprocal Gamma factor is entire, giving `exists_differentiable_chartMoment_of_parity` and hence the corresponding binomial and Fourier mode results.

If translation by \(\pi\) multiplies the trigonometric polynomial by \((-1)^\varepsilon\), every Fourier coefficient of the opposite parity vanishes. The finite sum of the regularized Fourier modes therefore uses the common factor `parityRegularizer ε`. This factor is nonzero whenever \(\operatorname{Re}(u)+\varepsilon>0\).

## Fourier multiplier on the convergence half-plane

`modeIntegral` integrates the angle kernel against the rotation mode
`expMode k`. For `Re u > 0`, `modeIntegral_recurrence` integrates the
derivative of `(sin θ)^u expMode (k+1) θ`. This function vanishes at both
endpoints. Expanding the derivative in the modes `k` and `k+2` gives the
two-term recurrence of `RealBlockMultiplier.genericSeq`. Reflection in
the cotangent variable supplies the sign for negative modes.

The cotangent substitution identifies the zeroth mode with the zeroth
moment. Its Gamma evaluation gives `Gammaℝ(u) / Gammaℝ(u+1)`. For mode
one, the linear cotangent term integrates to zero by reflection and the
constant term gives `i` times the zeroth mode at `u+1`.
`modeIntegral_eq_gammaReal_mul_genericMultiplier` combines these base
values with the recurrence on each parity class. The multiplier for
parity `ε` is scaled by `i^ε Gammaℝ(u+ε) / Gammaℝ(u+ε+1)`.

`angleIntegral_translate_eq_fourierMultiplier` expands the translated input into
its finite rotation spectrum. The modes of the opposite parity vanish, so the
common Gamma quotient factors out of the sum. The remaining finite multiplier is
analytic for \(\operatorname{Re}(u)>-1\) because all its mode denominators have
positive real part there. If every mode factor is nonzero, vanishing of the
multiplier at all angles forces the input to vanish. Taking each Fourier
coefficient of the output isolates the corresponding input coefficient, and
finite Fourier inversion recovers the input.
