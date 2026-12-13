# Inverting the real quarter turn

`KPRealQuarterTurnInverseStatement` formulates a reduction for a group with
lifted rotations \(k\), upper root elements \(x\), and positive coroots \(a\).
It assumes the cotangent decompositions of \(k(π/2)x(\cot θ)\) and
\(k(-π/2)x(\cot θ)\), with respective rotation factors \(k(θ)\) and
\(k(θ-π)\). For real character data \(d\), `KPRealRootLaws` requires
left invariance by \(x(t)\) and transformation under \(a(t)\) by
\(\exp((d.\mathrm{exponent}/n+ν_i-ν_j+1)t)\).

Let \(F\) satisfy these laws, with forward normalized continuation \(M\) for
the positive quarter turn. Fix \(ν\) with
\(-1<\Re(d.\mathrm{exponent}+n(ν_i-ν_j))<1\) and let \(ν'\) interchange the
specified two coordinates. The reverse input \(G\) satisfies the root laws
for the inverse character. The hypotheses on a set \(T\) of base points
require that on each rotation slice through \(g\in T\),
\[
 F(η,k(t)g)=B(η)f(t),\qquad G(η,k(t)g)=C(η)M(ν,k(t)g),
\]
with \(B,C\) entire, \(C(ν')=1\), and \(f\) a `KPRealAngleAmplitude`.
Every reverse kernel at \(y\) must be the reverse kernel at some \(g\in T\)
evaluated at \(s+αt\), times an entire multiplier \(P(η)\), where \(α\ne0\)
and \(P(ν')|α|^{-1} F(ν,g)=F(ν,y)\).

`kpRealQuarterTurnInverse` constructs a normalized continuation \(N\) for
the negative quarter turn satisfying \(N(ν',y)=n F(ν,y)\) everywhere.
The root laws give the sine power in both cotangent charts. The rotation
addition law makes the forward chart at \(k(t)g\) use the shifted amplitude
\(f(θ+t)\). Thus `kpRealCotangentContinuationPair` applies on \(T\), and
evaluating the forward slice identity at zero gives the required inverse
there. Translation and nonzero scaling preserve measurability and integrability.
The change of variables contributes \(|α|^{-1}\), so multiplication of the
base point continuation by \(P(η)|α|^{-1}\) gives the result at \(y\).
