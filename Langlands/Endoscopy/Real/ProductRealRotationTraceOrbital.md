# Orbital integrals in mirror coordinates

Let $Y$ be the norm-one subgroup, identified with the full real-points group
of the model by `compact_zeroGroup`. Write $\sigma$ for `mirrorAction` at $-1$,
$r$ for the chart mirror, $\iota$ for `normOneInclusion` into the real orthogonal
group and $\delta(y)=\iota(y)r$ for the negative coset coordinate. Define
$$
  a(y,g)=\sigma(gy)g^{-1},\qquad
  I_b(y)=\int_Y b(a(y,g))\,d\mu(g).
$$
These are `orbitArgument` and `mirrorOrbital`. The measure in this formula is
on the whole group $Y$. There is no division by a centralizer volume.
`characterKernel_orbitArgument` identifies the argument with the one used in
`ProductRealRotationTraceSmoothing`.

## Uniform support and convergence

Assume the rotation model is bicontinuous. `mirror_orbitArgument` gives
$$
  r\iota(a(y,g))=\iota(g)\delta(y)\iota(g)^{-1}.
$$
For compact $K$ in `regularLocus` and compact $Q\subseteq Y$, apply
`exists_isCompact_conjugators` to $\delta(K)$ and $r\iota(Q)$. Every initial
point has simple twisted coordinates, so the isotropic subspace obstruction
applies. Pulling the compact bound back by the closed embedding $\iota$ and
inverting bounds all $g$ with $a(y,g)\in Q$ for some $y\in K$ by one compact
set.

For compactly supported $b$ this proves compact support in $g$ at every regular
elliptic $y$. Along every compact exhaustion truncation of the integral becomes
exact simultaneously on $K$. If $b$ is also continuous and the measure locally
finite, the integral converges absolutely there and $I_b$ is continuous on
`regularLocus`. Indeed, on each compact subset one fixed compact integral
suffices. Continuity on compact sets detects continuity on the locus by first
countability. No boundary values are asserted.

For Haar measure, `mirrorOrbital_conjugate` proves invariance under conjugation
of $\delta(y)$ by the special orthogonal group in model coordinates. Such
conjugation replaces $g$ by a right translate. The norm-one group is unimodular.
The equality holds for the total integrals even outside the convergence result.
The compact support hypothesis used for convergence is a separate requirement
when applying this construction to a smoothed character.
