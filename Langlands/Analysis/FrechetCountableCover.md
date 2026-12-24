# An open surjection from a countable linear cover

Let $T_i:E_i\to F$ be a countable family of continuous real linear maps.
Assume that every $E_i$ is a complete first-countable locally convex
space with its additive uniformity, and $F$ is a first-countable Hausdorff
Baire topological vector space. If the ranges cover $F$ (`LinearCover`),
then `LinearCover.open_stage` produces one $T_i$ which is surjective
and open. No nesting of the ranges is required.

By the Baire property at least one range is nonmeagre. For the
corresponding map $T$, the image of each zero neighborhood $U$ is also
nonmeagre. Otherwise the countably many preimages of $T(U)$ under
multiplication by $2^{-n}$ would be meagre and cover the range. Now
choose a zero neighborhood $V$ such that $V-V\subset U$. The closure
of $T(V)$ has interior, so its difference with itself contains a zero
neighborhood. This difference lies in the closure of $T(U)$.

`surjective_of_range_not_meagre` adapts the successive approximation
argument in `Langlands.Analysis.FrechetOpenMapping`. Take decreasing
neighborhood bases $U_n$ and $V_n$ in source and target with
$U_{n+1}+U_{n+1}\subset U_n$. Put
$$W_n=V_n\cap\overline{T(U_{n+1})}.$$
Scale the desired target by a nonzero scalar so that it belongs to $W_0$.
Starting with zero, correct the approximate preimage by an element of
$U_{n+1}$ so that the residual moves from $W_n$ to $W_{n+1}$. This is
possible by the closure property just proved. The correction bounds
make the sequence Cauchy, so its limit maps to the scaled target. Undo
the scaling, then apply `frechetOpenMapping` for openness.

An application is the comparison of compact support stages in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.2(1), p. 121. For projections of closed comparison graphs,
the conclusion gives a single stage for all vectors in the target.
