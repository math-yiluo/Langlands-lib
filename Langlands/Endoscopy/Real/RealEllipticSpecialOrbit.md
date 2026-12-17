# The real special orthogonal orbit and the spin cover

In the paired coordinates `RealSpecial` asks for an isometry of determinant
one fixed by the real structure. The set `specialOrbit D` uses all such
matrices $M$. Its elements are the functionals $T\mapsto D(MTM^{-1})$.
The definition specifies the conjugated matrix $Y$ by $YM=MT$.

`asymptoticCone` uses the positive rescalings tending to zero of Adams and
Kaletha, *Discrete series L-packets for real reductive groups*,
arXiv:2409.13375v1, §3.3 between Proposition 3.3.3 and Lemma 3.3.4.
It records convergence of the rescaled complex-linear forms pointwise on the
real form. `tendsto_of_rational` extends this to the complexification.

## A fixed translate

For positive rank, `translate_inCone` shows that membership of
`whittakerCovector m` in this asymptotic cone gives a single $F$ in the
real special orthogonal orbit of $D$ for which `EllipticCone.InCone` holds.
The latter uses spin elements fixed by real conjugation. The distinction
matters since a real special isometry need only have a complex spin lift.

`lift_specialOrbit` uses complex surjectivity and cancels the vector matrix
to identify each translate. Write $g_n$ for the resulting lifts and $S$ for
real conjugation. The differences $g_n^{-1}S(g_n)$ are central and have only
two possibilities by `kernel_difference`, `central` and `only_one`.
The proof extracts a strictly increasing subsequence on which either every
lift is fixed or none is. In either case `fixed_ratio` shows that with $a$
the first lift on that subsequence, every $a^{-1}g_n$ there is fixed.
Taking the first translated functional for $F$ now gives precisely the
required limit. This argument is internal to the spin realization and
uses no connectedness hypothesis on the group of real points.
