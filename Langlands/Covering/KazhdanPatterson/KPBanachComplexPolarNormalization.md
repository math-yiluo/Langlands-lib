# Banach-valued normalization of the complex polar integral

The complex rank-one kernel in the pole-clearing argument of Kazhdan and
Patterson, *Metaplectic forms*, Proposition I.6.1, p. 102, gives the scalar
polar calculation in `KPComplexPolarMellin`. The same calculation applies
to amplitudes in a complex Banach space with scalar multiplication in the
angular and radial weights.

`TruncatedMellin.exists_smul_truncatedMellin_extension_with_value` gives the
general Mellin step. For a locally integrable Taylor remainder bounded by
`C t^N` on `(0, 1]`, the remainder integral is holomorphic where
`Re(s) > -N`. An entire multiplier `D` that vanishes at `-j` whenever
the Taylor coefficient `aⱼ` is nonzero replaces each term `D(s)/(s+j)`
by the divided slope of `D` at `-j`. In the right half-plane, cancellation
of the nonzero product of the pole factors in the cleared numerator proves
agreement with the normalized integral. If `N > 0` and `D(0) = 0`, only
the constant Taylor coefficient contributes at zero, with value
`D′(0) • a₀`.

`kpBanachComplexPolarNormalization_spec` applies this result to a disk
amplitude continuous on the closed unit disk and twice continuously
differentiable over `ℝ` on the closed disk of radius `1/2`. Two
mean-value estimates bound the remainder after subtracting the constant
and real-linear terms by a quadratic in the radius near zero. Continuity
on the full disk extends the quadratic bound to radius one. The
real-linear term has the form `z • v + conj(z) • w`. Integration of the
integer angular weights over one period then shows that the constant
coefficient can survive only at angular order zero and the linear
coefficient only at orders `±1`.

For angular order `d` and Mellin parameter `s = 2u`, the entire multiplier
is `Γℂ(n(s + |d|)/2)⁻¹`. It vanishes at `s = 0` and `s = -1` whenever the
corresponding Taylor coefficient is nonzero. The resulting Banach-valued
map is holomorphic on `Re(u) > -1` and agrees on `Re(u) > 0` with the
reciprocal gamma factor times the truncated Mellin integral of
`banachComplexAngularAverage`.
