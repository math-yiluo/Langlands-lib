# Opposite scalar angle continuations at real places

`KPRealAngleAmplitude n ε F` describes either a trigonometric polynomial with
half-turn sign \((-1)^ε\) in degree one, or a continuously differentiable
amplitude on the circle of length \(4π\) with finite-dimensional translation
span and full-turn sign \(-1\) in degree two. In the latter case \(ε=0\).

`kpRealAngleContinuationPair` proves `KPRealAngleContinuationPairStatement`.
Write \(Q(z)=1/\Gamma_{\mathbb R}(z+ε)\). For each rotation \(t\) the
forward value \(H(u,t)\) is holomorphic on \(n\Re u>-1\) and satisfies
\[
 Q(nu+1)H(u,t)=Q(nu)\int_0^π (\sin θ)^{u-1} F(θ+t)\,dθ
\]
for \(\Re u>0\). For fixed \(-1<n\Re u<1\) the intermediate amplitude
\(H(u,\cdot)\) is continuous. The reverse value \(J(v)\) is holomorphic
on \(n\Re v>-1\) and satisfies the same integral formula there for
\(\Re v>0\), replacing \(F(θ+t)\) by \(H(u,θ-π)\) and \(u\) by \(v\) in
the weight and gamma factors. The inverse identity is \(J(-u)=n F(0)\).

This is a scalar consequence of `kpRealLinearAngleInverse` and the double
circle transform of `KPRealRotationContinuation`. For the linear transform,
translation by \(π\) multiplies each Fourier coefficient by the prescribed
sign. Multiplying the coefficients by the normalized mode multipliers preserves
this relation and the frequency bound, so the second integral formula applies.
For the double circle, the weight is integrable by the zero mode integral
and the translates are uniformly bounded in supremum norm. Hence evaluation
at any angle commutes with the vector integral. The regularity and opposite
inverse of `kpRealRotationFiniteSpan` give the second transform and its
value at the negative parameter. Both arguments use forward shift zero and
reverse shift \(-π\).
