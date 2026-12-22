# Arthur factors on a graded wall

`WallSpectrum.real` and `WallSpectrum.complex` take a list of tempered
Weil presentations with positive integral degrees and common choices
of additive character and measure scale. This packages the graded
multiplication used for the normalizer in AGIKMS, arXiv:2410.13504v3,
§1.7 p. 25 and Appendix A.6 p. 151. Repeated degrees and degrees greater
than one are allowed. The identification of the presentations and
degrees with a particular adjoint representation is a separate input.

For constituents \(X_i\) and degrees \(d_i\), `forward` and `backward`
give
\[
 c(z)=\prod_i C_{X_i}(d_i z), \qquad
 c'(z)=\prod_i C_{X_i^\vee}(-d_i z).
\]
Both are meromorphic everywhere and analytic on the imaginary axis.
For analyticity, the shifted \(L\)-arguments have real part one and
epsilon never vanishes. For `forward_ne` and `backward_ne`, positive
degree makes the variable substitutions injective, so the punctured
nonvanishing of each factor persists under substitution.

`density` multiplies the explicit factors of `ArchimedeanWallDensity`
with the same graded arguments. The affine substitutions \(1\pm d_i z\)
also preserve punctured neighborhoods. Thus `mul_eq_density` gives
\(c(z)c'(z)=\operatorname{density}(z)\) on some punctured neighborhood
of any point. This proves meromorphy of the density, and `cancel`
multiplies the identity by its reciprocal where all factors are nonzero.
On the imaginary axis, `backward_eq_conj` follows by taking the
conjugate in each grade, and `density_imaginary` identifies the density
pointwise with \(|c(z)|^2\), even at a zero.
