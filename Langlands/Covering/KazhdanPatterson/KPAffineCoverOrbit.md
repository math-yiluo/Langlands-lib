# Orbital integrals of a single affine generic character on a tame cover

`kpAffineCoverOrbit` proves `KPAffineCoverOrbitStatement`. Let $G$ be
$\mathrm{GL}_{m+1}(F)$ over a nonarchimedean local field of characteristic
zero. Let $p$ be the continuous projection of a topological central cocycle
extension of $G$ with Borel measurable space and kernel killed by $n$,
where $n$ is prime to the residue characteristic. Suppose the compact open
subgroup $S$ projects onto the Iwahori radical $I^+$ and consists precisely
of the $n$th powers of lifts of elements of $I^+$, as in `kpAffineSplitting`.

Choose a uniformizer, a nontrivial additive character of the residue field
and nonzero residue weights at all affine simple roots. Pull the resulting
`affineGenericTest` back along $p$ on $S$ and extend by zero. The result is
a cover supercusp form and its orbital integrals at good lifts of regular
semisimple nonelliptic elements vanish for every regular right invariant
measure on the centralizer quotient.

## Proof

This is a consequence of tame power inversion and the ordinary vanishing
theorem for cusp forms. If $x=y^n\in S$ with $p(y)\in I^+$, then a sequence
of inverse powers of $p(x)$ converges to $p(y)$ by the tame limit in
`KPAffineTamePower`. Thus whenever $p(axa^{-1})\in I^+$, closedness gives
$p(aya^{-1})\in I^+$, so $axa^{-1}\in S$.

Consequently a conjugacy orbit upstairs either misses $S$ or meets $S$
everywhere above $I^+$. For any linear test supported in $I^+$ the pullback
on that orbit is zero or agrees with the linear test on projection.
`kpAffinePullback.orbit_sum` applies the same argument to central translates
by the finite kernel with arbitrary complex weights. The weighted sum on a
fixed orbit is a constant multiple of the projected test.

The ordinary affine test has vanishing constant terms. The theorem
`BaseChange.cuspFormOrbitalVanishing` and comparison of invariant measures
give vanishing on nonelliptic regular semisimple orbits, which passes to the
pullback by the orbit calculation. For the cover supercusp condition, on
each translated unipotent subgroup the translation constructed in
`KPAffineCoverTest` multiplies the integrand by a nontrivial additive
character value. Left invariance forces the integral to vanish.
