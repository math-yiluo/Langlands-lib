# Multiplicative convolution of continuous functions of compact support

`compactlySupportedMulConvolution` realizes the left-Haar convolution
\((f*g)(x)=\int f(y)g(y^{-1}x)\,d\mu(y)\) as a continuous function of
compact support. It works for real and complex scalar functions. The
convention agrees with `Langlands.Hecke.convolutionIntegral` and the
convolution product in Cowling, Haagerup and Howe,
*Almost L² matrix coefficients* (1988), Theorem 1.

The integral can be taken over the fixed compact support of \(f\), so
continuity follows from continuity of parameter-dependent integrals.
The output is supported in the product of the two compact supports.
Pointwise domination of complex kernels by real kernels passes through
convolution by the triangle inequality and monotonicity of the integral.

The weighted integral of \(f*g\) with a continuous weight \(w\) equals
\(\int f(y)g(z)w(yz)\,d\mu(z)\,d\mu(y)\). Fubini applies since the
kernel is supported in the image of the product of the compact supports
under the homeomorphism \((y,z)\mapsto(y,yz)\). Left invariance then
gives the change of variables, and the constant weight gives the ordinary
integral formula.
