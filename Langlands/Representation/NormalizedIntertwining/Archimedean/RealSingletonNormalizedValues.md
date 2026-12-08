# Fourier coefficients of a normalized real singleton exchange

`RealSingletonFourier.RealSingletonNormalizedFourierValueStatement`
computes the effect of a normalized adjacent exchange on the Fourier
coefficients along a left compact rotation of a fixed compact element.
The singleton blocks are irreducible admissible. Each contains the
specified determinant character, and its vectors evaluate by that
character times their value at the identity.

Let \(u=s_i-s_j+d_i.\mathrm{exponent}-d_j.\mathrm{exponent}\) be the
effective difference and \(\epsilon\in\{0,1\}\) the parity of the
character pair. The presentation must be regular at \(s\), and
genericity excludes \(u=\pm(\epsilon+2m+1)\) for \(m\geq 0\).
In mode \(\ell\), the output coefficient is the input coefficient
multiplied by `genericMultiplier u ε ℓ` and the residual normalization
scalar `realNormalizedCharacterSwapScalar`.

On a convergence chamber, the signed additive chart gives the
unnormalized integral as the compact angle transform times the Haar
scale. Rotation by \(\pi\) gives the parity relation, so modes of the
other parity have zero input and output coefficients. The angle
transform formula for the remaining modes cancels the real Gamma
ratio in the normalization of Mœglin–Waldspurger, §I.1, printed p. 607.
[Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)

The compact input is fixed under transport of the exponents. Its
rotation orbit is a finite trigonometric polynomial, so a finite
product of affine factors clears the multiplier denominators. At
each compact evaluation the cleared equality is entire in the
parameters. The identity theorem extends the equality from the
convergence chamber, and regularity and genericity allow cancellation
before taking the Fourier coefficient.
