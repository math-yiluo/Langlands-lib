# Assembling regular chamber blocks at a finite level

`blockAssembly` proves `BlockAssemblyStatement`. The standard intertwining theorem, the adjacent-wall identities and the local removal of unitary poles are hypotheses. The proof constructs the block separately at each allowed compact-open level.

The construction `standardPairs` from `StandardPairs` provides common fixed-space coordinates and the continued pairs of operators on a dense open set $S$. Its `regularData` argument applies the wall hypothesis to obtain the regular family data on $S$. The unitary hypothesis now supplies a Laurent representation for the weight on $S$ at each torus point, with a denominator nonzero at that point.

## A single denominator

`LaurentWeight.global` works with a vector-valued function $W$ on the torus. For each $t$ let $p_t,q_t$ be the supplied Laurent polynomials with $q_t W=p_t$ on $S$ and $q_t(t)\ne 0$. The nonvanishing loci of the $q_t$ form an open cover by continuity of finite Laurent sums. Compactness of the torus gives a finite subcover indexed by $I$.

For a scalar polynomial $q$ and vector polynomial $p$, `combine` adds the terms $\overline{q_y}p_x$ at exponents $x-y$. The phase at $x-y$ is the phase at $x$ times the conjugate phase at $y$. Thus `ev_combine` evaluates this Laurent polynomial as $\overline{q(s)}p(s)$. Summing these products over the subcover gives Laurent polynomials with evaluations

$$
 Q(s)=\sum_{t\in I}|q_t(s)|^2,\qquad
 P(s)=\sum_{t\in I}\overline{q_t(s)}p_t(s).
$$

The first sum is strictly positive at every point because the chosen sets cover the torus. Summing the weighted identities gives $QW=P$ on $S$. Applying this to the endomorphism-valued chamber weight, the proof replaces the numerator and denominator of the initial block by $P,Q$. The coordinates, continued operators, and regular family data remain unchanged.
