# Integral unit factors on a rational orbit and a lift of its power

`kpTraceTailUnit` is zero outside the preimage of the integral group and takes the inverse coefficient character of the left coordinate on that preimage. This uses the normalized cocycle coordinates, in which the lifted tame level has coefficient one.

Suppose $x^n$ is regular semisimple, the coefficient group is killed by $n$, and a restricted family $z$ in the covering groups projects adelically to the rational matrix $x^n$. `kpTraceTailUnit_eventually` proves that outside a finite set of places the value of the covering unit factor on every conjugate of $z_v$ is the characteristic function of the integral group on the corresponding conjugate of $x$. The exceptional set can depend on $x$ and $z$.

By `kpTrace_integral_pow_iff`, the two support conditions agree uniformly in the local conjugator. At almost all places the integral group is the prescribed tame level and $z_v$ belongs to its lift. There the lift of $x$ in the level has $n$th power $z_v$ by uniqueness in the lifted level. Conjugation preserves this power relation. On the common support `pow_eq_kpNthPowerLift` permits taking the power of the split lift of the integral conjugate, so its coefficient is one. This argument concerns a fixed rational orbit and does not assert transfer of the unit for all orbits at a fixed place.
