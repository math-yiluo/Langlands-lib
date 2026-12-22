# Refining the Levi and the Weyl integration quotient

In the multiplicativity argument of AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, replacing the inducing representation by an induction inside its Levi introduces a second parabolic. This module gives the geometric map of quotients used to compare the two Weyl integrals in `WeylLift.Projection.test`.

Write $P[A]$ and $Q[B]$ for the refinements of $P$ and $Q$ by parabolics of their respective zero Levis. Assume that the outer Weyl lift $w$ and the refined lift $W$ have the same representative $s$. Inclusion of $N_Q$ in $N_{Q[B]}$ induces a continuous injection
$$
  (N_Q\cap s N_P s^{-1})\backslash N_Q
    \longrightarrow
  (N_{Q[B]}\cap s N_{P[A]}s^{-1})\backslash N_{Q[B]} .
$$
`projection` constructs the map. `projection_injective` and `continuous_projection` prove these properties. `projection_surjective` proves surjectivity if $w$ pulls $N_B$ into $N_A$.

For injectivity let $n\in N_Q$ with $g=s^{-1}ns\in N_{P[A]}$. The inverse powers of the regular split exponential for $Q$ contract $n$ to $1$ by the description of $N_Q$ as a contraction subgroup. Conjugating by $s^{-1}$ gives contraction of $g$ by a split element for $P$. Write $g=mu$ with $m$ in the inner radical and $u\in N_P$. The split element centralizes $m$ and normalizes $N_P$, so $m^{-1}$ times the contracting sequence stays in $N_P$. Closedness implies $m^{-1}\in N_P$, hence $g\in N_P$. Applying this criterion to the quotient relation gives injectivity.

Continuity follows from the quotient topology. For surjectivity factor a representative as $yn$ with $y\in N_B$ and $n\in N_Q$. The assumption on $w$ puts $y$ in the refined denominator, so $n$ represents the same class. Agreement of any independently normalized measures under this map is a separate condition.
