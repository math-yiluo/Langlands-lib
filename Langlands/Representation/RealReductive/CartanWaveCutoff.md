# Moving cutoff and flux bound

The cutoff \(\eta(\rho_\varepsilon(g)-r-t)\) uses Mathlib's smooth transition
\(\eta\) and the smoothed Cartan radius \(\rho_\varepsilon\) from
`CartanRadialSpeed`. It vanishes where \(\rho_\varepsilon(g)\leq r+t\)
and is strictly positive elsewhere. It is smooth in \(g\) for
\(\varepsilon>0\) and invariant under right multiplication by \(K\).

Write \(m=\eta'(\rho_\varepsilon(g)-r-t)\). Monotonicity gives \(m\geq 0\).
The time derivative of the cutoff is \(-m\). Its directional derivatives
along the horizontal frame are \(m d_i\), where \(d_i\) are the corresponding
directional derivatives of \(\rho_\varepsilon\). Its compact derivatives
vanish. By the speed bound, \(\sum_i d_i^2\leq 1\). Applying
\(2ab\leq a^2+b^2\) to \(a=|d_i||v|\), \(b=|w_i|\) yields the bound
\[
\left|2\sum_i m d_i \operatorname{Re}(\overline{w_i}v)\right|
\leq m\left(|v|^2+\sum_i |w_i|^2\right).
\]
Here \(v\) and \(w_i\) represent the velocity and horizontal derivatives
in the wave energy identity.

The radius comparison in `CartanTubeGeometry` gives two further facts
for a cutoff started at \(r+\varepsilon\). It vanishes at \(t=0\) on the
exact tube of radius \(r\). At any point of exact radius greater than
\(r+t\), it is positive for sufficiently small positive \(\varepsilon\).
