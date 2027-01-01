# The Haar scalar in orbital transport

`orbitCalibration` proves `OrbitCalibrationStatement`. Write $H,K$ for the
stabilizers of $A.x,B.x$. Equivariance and injectivity identify $H$ with $K$
by $\alpha(j)=h c(j)h^{-1}$. Both translations preserve the ambient Haar
measure, so $\alpha$ preserves it as well. The stabilizer $K$ is closed by
continuity of its orbit map, hence locally compact. It also inherits second
countability.

Choose stabilizer measures $ds,dt$ compatible with the two given quotient
measures. Uniqueness of Haar measure on $K$ gives a positive scalar $d$ with
$dt=d\,\alpha_*ds$. Transport the first compatible triple by $\alpha$.
`IsCompatible.smul_eq_smul` gives $q_*A.\nu=d B.\nu$ for the induced map $q$
on left quotients. Postcompose with right translation by $h$, preserving the
scaled target measure. The resulting map sends $[j]$ to $[h c(j)]$. The orbit
point at this coset is $E(j^{-1}\cdot A.x)$. Changing variables in the integral
therefore proves the claimed formula for tests agreeing through $E$ on the
first orbit.

If `OrbitTransport` holds, `OrbitTransport.measure` gives a measure-preserving
map with the same coset formula and the integral calculation gives equality.
Conversely, equality with a nonzero second integral forces $d=1$. The chosen
stabilizer measures and $\alpha$ then furnish all fields of `OrbitTransport`.
