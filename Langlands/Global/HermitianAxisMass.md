# Comparison of the two frame orbit masses

For an axis $s$, `FrameAxis.orbitMass` is the real mass of its congruence
orbit with respect to the fiber at $L(s.\mathrm{level}(a))$, where
$L$ is an additive map on the algebra and $a$ the coefficient. Thus the
middle vector uses level zero and the first vector uses $L(a)$.

`IsComplementFrameTwist.orbitMass_scale` compares coefficients $a,d$
with congruence levels on a common compact open lattice, filtrations
on the same idempotent summand with a common half scalar, and a twist
on the complement. Assume continuous fiber densities for the two
norms followed by $L$, with additive Haar source and level measures,
fibers finite on compacts and compact orbits for $d$. The involution
and $L$ are continuous. For each axis an additive homeomorphism of
levels must preserve the second level measure and realize `twistLevel`
via $L$ on symmetric elements. Under the stated topological hypotheses,
there is a single positive real $k$ multiplying both masses for $a$ to
give the corresponding masses for $d$.

To see this, use the weighted source measure for $d$ and its level
measure as references. The ratio $m$ of the weighted source Haar
measures and the ratio $n$ of the level Haar measures are positive.
`IsFrameFiltrationAt.fiberChart` gives charts at either vector. Compose
the first chart with `twistCube` and the given level homeomorphism.
`deviation_twistCube` identifies the resulting level maps, and each
centered level is zero. The common measurable test `orbitTest` for $d$
has the original orbits as preimages within the charts. Consequently
`IsFiberChart.mass_eq` gives the claim with $k=n/m$.

`orbitMass_ratio_eq` specializes to symmetric trace coordinates over a
commutative topological rational algebra, using `FrameAxis.traceTwist`
and its Haar invariance. Cancelling $k$ gives equality of the ratios
of middle to first masses. This uses the convention of division by zero
in Lean and requires no positivity hypothesis on the orbit masses.
