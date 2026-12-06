# The rank-one limit in the discriminant fiber measures

Let \(f\) be a compactly supported Lipschitz test in the real axial and complex
coordinates. For positive \(t\) tending to zero, divide the fiber integrals by
\(2\pi t\). On the definite level \(x^2+|z|^2=t^2\) the limit is \(f(0,0)\).
For the form \(x^2-|z|^2\), the elliptic integral at \(t^2\) minus the split
integral at \(-t^2\) has limit \(-f(0,0)\) with the same normalization.
Consequently split vanishing near zero gives the signed elliptic limit.

For the indefinite case, integration in the angle yields a Lipschitz function
of axial coordinate and radius. Fubini's theorem identifies its axial profiles
with twice the fiber integrals. Compact support allows an axial truncation, and
the excluded endpoints on the elliptic level have Lebesgue measure zero.
The normalized difference of the profiles tends to minus their angular
integral at the origin, which is \(-2\pi f(0,0)\).

For the definite case the polar rectangle gives total mass \(2\pi t\).
The measure is concentrated on its quadratic level, whose points all have norm
at most \(t\). The normalized difference from \(f(0,0)\) is therefore bounded
in norm by the Lipschitz constant of \(f\) times \(t\).

Two bounds hold for every \(t>0\), not only in the limit.
`norm_rankOneFiberDifference_le` takes an \(L\)-Lipschitz test bounded in
norm by \(M\) that vanishes when the axial coordinate lies outside
\([-R,R]\) with \(R\ge0\). It bounds the normalized elliptic-minus-split
difference in norm by \(2RL+M\). The angular integral is
\(2\pi L\)-Lipschitz and bounded by \(2\pi M\), and the uniform profile
bound applies to it. `norm_rankOneFiberDefinite_le` bounds the normalized
definite integral by \(M\), because the definite fiber has total mass
\(2\pi t\). These bounds control the limits for a family of tests whose
Lipschitz and supremum constants tend to zero.
