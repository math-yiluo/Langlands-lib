# Real root integral inversion with scalar height factors

`KPRealCotangentContinuationPairStatement` concerns two distinct coordinates
\(i,j\), a nonzero natural degree \(n\), and real character data \(d\) with
exponent \(a\) and parity \(ε\). Put \(z(ν)=n(ν_i-ν_j)\),
\(u(ν)=a/n+ν_i-ν_j\) and \(v(η)=-a/n+η_i-η_j\). The forward value
\(M(ν,t)\) at each rotation is holomorphic where \(\Re(a+z(ν))>-1\).
Where \(\Re(a+z(ν))>0\), it represents a root integral with cotangent
amplitude \(B(ν)F(θ+t)\) and parameter \(u(ν)\), normalized by the ratio of
the denominators of the Tate factor of \(d\) at \(z(ν)\) and \(z(ν)+1\).
Here \(F\) satisfies `KPRealAngleAmplitude` for \(n,ε\).

Fix \(-1<\Re(a+z(ν))<1\). Suppose the reverse kernel has cotangent amplitude
\(C(η)M(ν,θ-π)\) and parameter \(v(η)\) for \(\Re(-a+z(η))>0\).
Both scalar multipliers \(B,C\) are entire. Then the reverse kernel is
measurable and integrable on this convergence region. The reverse value \(N\),
normalized using the inverse character, extends holomorphically to
\(\Re(-a+z(η))>-1\), and for any \(ν'\) with \(ν'_i=ν_j, ν'_j=ν_i\),
\[
 N(ν')=C(ν')B(ν)\,n F(0).
\]
All integral comparisons in Lean are written after clearing denominators.

The proof `kpRealCotangentContinuationPair` applies `kpRealAngleContinuationPair`
with the affine parameters above. The cotangent substitution is
`HasCotangentAmplitude.integral_eq_angleIntegral`. The Tate denominator at
\(z(ν)+s\) is the reciprocal real gamma factor at \(nu(ν)+ε+s\).
`kpRealRootValue_eqOn` cancels the common factor at \(s=1\) in the convergence
region and uses the identity theorem on the convex open half-space. Thus
\(M\) is \(B\) times the forward angle continuation on the entire domain.
Substitution into the reverse amplitude gives its continuity in the angle,
hence integrability of the kernel by `HasCotangentAmplitude.integrable`.
The continuous inverse cotangent coordinate gives measurability. The reverse
angle continuation multiplied by \(C(η)B(ν)\) gives \(N\), and
\(v(ν')=-u(ν)\) gives the displayed formula.
