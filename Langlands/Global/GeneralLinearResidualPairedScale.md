# Decay from both height tests

For scale $T\ge 1$, write $a=\|z-s\|$ and
$b'=\|(-\overline z)\circ\tau-s\|$. The two height tests in a Gram
pairing give the product of decay denominators
`pairedScale` $=(1+Ta)(1+Tb')$. On a family of planes, `pairedKernel`
divides a kernel $H$ by the $m$-th power of this product. This preserves
integrability on each plane because the product is continuous and at least
one.

Suppose `HasScaledPlaneGrowth` bounds the original kernel by a constant
times $T^q(1+\|z\|)^N$. If $(-\overline s)\circ\tau=s$, assume also
`HasLocalPlaneBound`, a uniform bound by a constant times $T^q a^m$ in a
neighbourhood of $s$ on the planes. Then `HasScaledPlaneGrowth.paired`
proves the same global polynomial bound for the divided kernel with
$q$ replaced by $\max(q-m,0)$.

To see this, insert a factor $(a+b')^m$ in the original global estimate.
Near $s$ the local bound permits this for a matching permutation. For any
other permutation $b'$ is bounded below by a positive constant there by
continuity. Away from $s$, $a$ has a positive lower bound. Finally
$T(a+b')\le (1+Ta)(1+Tb')$. This argument isolates the scale gain from
the decay in `heightConcentration_decay` for use with the mass estimate
in `GeneralLinearResidualConcentrationScaling`.
