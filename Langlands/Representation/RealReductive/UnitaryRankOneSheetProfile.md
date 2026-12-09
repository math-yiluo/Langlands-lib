# Individual elliptic sheets of the rank-one discriminant

For \(t>0\), the elliptic orbit through \((t,0)\) lies on the positive
sheet of \(r^2-|z|^2=t^2\). Restricting the Lebesgue fiber measure to
that sheet gives half the product of axial and angular Lebesgue measure.
The trace-normalized orbital integral has the additional factor \(1/t\).
For \(0<t\le R\) and a continuous test that vanishes above the axial
cutoff \(R\), multiplying the normalized integral by \(t\) gives the
profile over \(t\le r\le R\).

For \(R>0\) and a Lipschitz test, the right derivative of this profile at
zero is \(-\pi f(0,0)\). The angular average is Lipschitz by
`HarrisShelstadRankOneFiberLimit`. The moving endpoint formula in
`UnitaryRankOneRadialIntegral` takes the negative of that angular
integral at radius zero, where it is \(2\pi f(0,0)\). The fiber measure
contributes the factor \(1/2\). Axial reflection preserves Lebesgue
measure and the discriminant, so it exchanges the two elliptic sheets
with the same trace normalization.
