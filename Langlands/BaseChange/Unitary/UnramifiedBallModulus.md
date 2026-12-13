# The simple modulus from volumes of large balls

`HeightShift.scale` compares the Haar measure of a sufficiently large ball of even
index $2b$ with its preimage under conjugation by a torus element of root valuation
$2a$. The latter has index $2(b+a)$ by `HeightShift.preimage`. If $w$ is the weighted
multiplicity in the given direction, the volumes are $q^{2bw}$ and $q^{2(b+a)w}$,
including the multipliable case. The simple subgroup modulus is therefore $q^{-2aw}$.

For arbitrary $m$, the product $(s^{-1}ms)m$ has root valuation zero. Its simple
modulus is one, so conjugation by the representative inverts the simple modulus.
`HeightShift.comparison` uses the product decomposition of the Borel modulus and
invariance of the kernel factor to take the positive square root of the resulting
ratio. At the coroot uniformizer the same product has zero **torus** valuation, so
its Borel half modulus is also one. Thus the full modulus there is the simple
modulus with $a=1$, and the half modulus is $q^{-w}$.

`rootModuli_of_balls` collects these conclusions with radical unimodularity and
normalization of the opposite radical. Its hypotheses include Iwasawa decomposition,
the simple root ball data, the radical decomposition and involutivity of reflections.
