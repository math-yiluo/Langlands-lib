# Countably many growth bounds for Hilbert–Schmidt smoothing

Let $T:E\to L^2(X,\mu)$ be a bounded linear operator on a complex Hilbert
space with values in complex functions modulo almost everywhere equality.
Assume every nonempty open subset of $X$ has positive measure.
`HasCountableL2Bounds` asks for a sequence of continuous square-integrable
real functions $g_n$ such that each $Tz$ has a continuous representative
$f_z$ satisfying $|f_z|\le g_n$ for some $n$ depending on $z$.
`hasCountableL2Bounds_of_growth` allows bounds $C|g_n|$ with both $C$ and
$n$ depending on $z$, by including all natural number multiples in the list.

`HasCountableL2Bounds.isHilbertSchmidt` is a way to use
`hilbertSchmidtDominatedEvaluation` when smoothing gives individual growth
estimates on an automorphic quotient. For each $n$ the vectors satisfying
the bound form a closed set. Indeed, convergence in the domain yields
convergence in $L^2$, hence almost everywhere convergence on a subsequence.
The limit satisfies the inequality almost everywhere, and continuity and
full support extend it to all points. The same full support gives linearity
of $z\mapsto f_z(x)$ for every $x$.

By Baire category some bound holds on a closed ball of radius $r>0$.
Subtracting the centre gives the bound $2g_n(x)$ on the radius-$r$ ball
about zero, so evaluation is continuous with norm at most $2g_n(x)/r$.
Its square has an integrable majorant, which gives the Hilbert–Schmidt
conclusion.
