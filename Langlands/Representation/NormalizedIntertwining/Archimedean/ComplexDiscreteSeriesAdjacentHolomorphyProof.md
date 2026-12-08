# Adjacent exchange of complex discrete series above −1

`complexDiscreteSeries_adjacent_holomorphicAt` proves holomorphy at
`s` of the normalized exchange of two adjacent irreducible admissible
complex discrete series blocks when `Re(s_i − s_j) > −1`.
`complexDiscreteSeriesAdjacentHolomorphy` states the same half-plane result.
`complexDiscreteSeriesAdjacentOpenStripHolomorphy` restricts the result to the open
unit strip, giving the complex case of `DiscreteSeriesAdjacentHolomorphyFor`.

The discrete series parameter of each block is a list of length one, so
the ambient shape is the singleton shape. The character realization of
an irreducible admissible `GL_1(ℂ)` block is a Langlands parameter because
its one-character standard module includes into the block. The
uniqueness of the parameter list then shows that the realizing character
has exponent of real part zero.

The rank-one integral presentation from
`ComplexSingletonNormalizedSwap` has denominator
`1 / Γ(s_i − s_j + t_i − t_j + |l_i − l_j|/2)`, where `t_i` and `l_i`
are the exponent and weight of the `i`th character. This divides the
denominator of the scalar normalizing factor with an entire quotient,
by the formula for `Γ_ℂ` and the entire epsilon factor.
`normalizedHolomorphicAt_of_den_factor` leaves the reciprocal of the
shifted pair `L`-factor as the denominator of the normalized
presentation. The argument of the shifted Gamma function has positive
real part under `Re(s_i − s_j) > −1`, so this denominator is nonzero.

The normalizing factor is that of Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1, p. 607. The argument uses the
singleton integral directly to obtain the complex adjacent case of
the regularity used in Proposition I.10, p. 639.
