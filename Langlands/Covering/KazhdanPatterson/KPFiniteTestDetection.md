# Detecting a positive square by finite test operators

`kpCompactTest` is the Schwartz–Bruhat density of the probability measure
on a compact open subgroup for the supplied Haar measure. Its integrated
operator in a norm-preserving action with continuous orbits is the orthogonal
projection onto the subgroup's fixed vectors. Indeed,
`integratedIsometricAction_indicator_subgroup` gives the subgroup mass times
this projection. The normalizing inverse mass cancels it.

`exists_kpFiniteTestProduct_trace_ne_zero` treats finitely many local actions
on a complex Hilbert space through a single norm-preserving action. Assume
the local groups are second countable locally profinite groups, distinct
local actions commute, and a nonzero bounded operator $B$ commutes with each
of them. Assume $P(f)B$ is trace class for every tuple $f$ of finite tests,
where $P(f)$ denotes `kpFiniteTestProduct`. Then for some $f$,
$$
  \operatorname{tr}(P(f)B^*B)\ne 0.
$$

Choose $x$ with $Bx\ne0$. At one place a compact open average can move a
nonzero vector by at most half its norm by continuity of its orbit. Apply
this to the successive images of $Bx$ in the order of application of the
operators. The list has no repetitions, so extending the tuple at each step
preserves the choices already made. This gives a product $Q$ with $QBx\ne0$.
The local projections commute by `fixedProjection_comm`, so $Q^*Q=Q$ by
induction on the list. In particular $Q$ is self-adjoint. Commutation of
$B$ with the integrals and hence with $Q$ gives
$(QB)^*(QB)=QB^*B$. The nonzero trace-class operator $QB$ has positive
square with nonzero trace by `operatorTrace_star_mul_self_pow_ne_zero` at
exponent one. This supplies a nonvanishing criterion for the distinguished
trace in `IsRankTwoOrdinaryTrace` when the commuting factor is $B^*B$.
