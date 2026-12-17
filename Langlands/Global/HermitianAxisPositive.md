# Positive mass of each distinguished congruence orbit

`HasContinuousFiberDensity.pos_of_cover` works with a nonzero fiber in
a continuous disintegration of additive Haar measure. Suppose a sequence
of level preserving additive homeomorphisms takes almost every point of
the fiber into a measurable set $S$ under at least one term of the
sequence. Then $S$ has positive fiber mass. Indeed each homeomorphism
scales source Haar measure by a finite scalar, so `map_fiber` gives the
same scaling on the chosen fiber. If $S$ were null, all its inverse
images would be null, contradicting the covering condition.

`FrameAxis.index` assigns the rational coefficient $a$ to the first
axis and zero to the middle axis. Let the rational algebra be finite
dimensional and simple, with every nonzero element a unit, the involution
of the second kind, and $a$ a symmetric unit. For a normalized frame
family with Haar factors and a compact open congruence lattice,
`IsNormalizedFrameFamily.axis_pos` proves strict positivity of the real
mass of either congruence orbit at its index.

By `IsNormalizedFrameFamily.ae_finiteFrameOrbit`, almost every point
of that fiber has the form $g^{-1}v_s$, with $v_s$ the chosen frame
vector. Take a countable dense sequence in the finite adelic isometry
group. Some term $z$ belongs to the open coset $Cg$ of the congruence
subgroup $C$, so $z g^{-1}v_s$ belongs to the desired orbit.
The action preserves the level, and `IsNormalizedFrameFamily.ne_zero`
ensures the nonzero fiber required by the covering argument. Compactness
of $C$ and continuity of evaluation give a compact orbit, hence finite
mass by `IsNormalizedFrameFamily.finite_on_compacts`.
