# Proof of the epsilon trace estimate

`EpsilonBound.epsilonBound` proves [`EpsilonBound.Statement`](EpsilonBound.md).
For the nonarchimedean bound (8) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.7.3,
pp. 1232–1233, the proof takes cuspidality and `Reduction` as hypotheses.
The latter supplies the finite set of central characters, replacement
modulo proper induction up to a unit phase, and finiteness of the
representatives at a fixed character and level. The proof also assumes
rapid decay for every representative in \(E\). The Schwartz condition in
VIII.1.7 (3)–(4), p. 951, tests tempered representations, whereas
`Unitary` alone does not impose temperedness.

## Summability of the coefficients

`summable_of_coordinates` treats an injection \(n\) into
\(\mathbb Z^J\) with finite \(J\) whose coordinates are restrictions
of real linear forms. Write \(k=2|J|\) and
\(m=\max(\{1\}\cup\{|n_i(x)|:i\in J\})\). The order-zero bound and
the order-\(k\) bounds for the coordinate forms give a common upper
bound \(C\) for \(m^k|c(x)|\). This includes the case \(J=\varnothing\).
Since \(\prod_i(1+|n_i(x)|)^2\le(2m)^k\), the coefficient norm is
bounded by the restriction of the summable product
\(2^kC\prod_i(1+|n_i|)^{-2}\). The product estimate uses
`TorusFourier.summable_prod_one_add_abs_sq_inv`.

For `summable_height`, `rationalCharacterLattice` gives a finite free
module of rational characters of the connected reductive source group.
Choose an integral basis of its submodule of twist-invariant characters.
Lift each realized height to a group element and take the integer
valuations of the basis characters at that element. Multiplying by
\(-\log q_F\), where \(q_F>1\) is the residue cardinality, recovers
the height coordinates. Equality on basis vectors gives equality of the
additive height maps on the whole submodule. Thus the coordinates
are injective and, after scaling the projections, satisfy the preceding
criterion.

## Proper descent and the level

`vanish_component` uses the orbital multiplier identity to show that
vanishing at a regular point persists on every slice. The slice at
the point's own height gives the original value. Each other slice
is fixed by its own cutoff, which evaluates to zero at the point.
`annihilate` evaluates a proper constant term of the slice at every
point regular in both spaces. Cuspidality gives zero, so
`SourceRestriction.eq_of_eval` makes the constant term zero in the
quotient. Span induction now handles all the induced forms.

`common_level` lifts the class to an almost compact test and applies
`HeightChart.uniform_cut`. Each slice is biinvariant at the resulting
compact open level. Its integrated action has image in the fixed
vectors, also after precomposition with the twisting operator. If
there are no fixed vectors, the finite rank trace equals the trace
on the zero subspace and vanishes.

## Uniformity

Write \(a_\pi(X)=\operatorname{tr}_\pi(q_X)\) for the trace on the
height-\(X\) slice of the epsilon class. For each \(\pi\in\Omega\),
`Reduction` gives \(\rho\in E\) and a scalar \(z\) of modulus one
such that \(\operatorname{tr}_\pi-z\operatorname{tr}_\rho\) belongs
to `induced`. Applying `annihilate` at every height gives
\(a_\pi(X)=z\,a_\rho(X)\), so the absolute coefficients coincide.
The Schwartz hypothesis on representatives and
`summable_height` give absolute summability. For each character in \(U\)
only finitely many representatives have nonzero fixed vectors at the common
level. Their finite union accounts for every absolute sequence except
possibly the zero sequence. Finally `estimate` bounds the trace by
the sum of the coefficient norms since the imaginary phases have
modulus one. The finite set of such sums has a common upper bound.
Taking its maximum with zero also handles an empty family. This gives
uniformity in the twist directly from the series, without needing
finiteness of \(\Omega\) or compactness of the parameter space.
