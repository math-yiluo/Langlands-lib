# Euler differentiation in nilpotent adjoint coordinates

For the adjoint chart \(e(p,w)=\operatorname{Ad}(a(p))(x+w)\), let \(h\) be
the Cartan element of `NilpotentNormalEuler` and let
\(A=1-\operatorname{ad}(h)|_W/2\) be its normal dilation.
The derivative in the normal direction satisfies
\[
De(p,w)(0,Aw)
=e(p,w)-[\operatorname{Ad}(a(p))h/2,e(p,w)].
\]
The proof differentiates the affine normal variable and uses
\([h,x]=2x\) and equivariance of the Lie bracket. The identity uses
Euler dilation of the full Lie algebra. For a semisimple Lie
algebra it gives the Euler vector-field calculation in Wallach,
*Real Reductive Groups I*, §8.3.7, pp. 300–301.

For an infinitesimally invariant distribution, the difference between
the chart Euler field and the normal dilation is a smooth linear
combination of the pulled-back infinitesimal adjoint fields. The
Jacobian-normalized restriction annihilates its divergence-corrected
test derivative. `normalizedAdjointChart_euler` then identifies
ambient Euler differentiation with the normal test action
\(-d_w f(Aw)-\operatorname{tr}(A) f\).
In Wallach's reductive setting the Euler field dilates the derived
summand and fixes the central coordinate. Its normal trace is taken
over the transverse directions in the derived summand.
