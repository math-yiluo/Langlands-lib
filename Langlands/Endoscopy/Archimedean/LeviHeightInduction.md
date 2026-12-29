# Height twists on the inducing twisted Levi

Mœglin–Waldspurger IV.1.2, p. 429, identifies imaginary translations of elliptic parameters with twists of the corresponding representations. In the trace formula of IV.1.4, p. 433, this translation takes place in the inducing Levi. `LeviHeightInductionStatement` describes its effect on the data for normalized induction.

Fix a parabolic pair $P$ with Levi $L$, a topological twisted space $B$ for the group and a twisted space $C$ for $L$ with map $\iota$ satisfying `IsTwistedParabolic`. Let $\omega$ be a continuous unitary character of the group. Take a unitary $\omega|_L$-representation $\sigma$ on $C$ whose ordinary action on the split part of $P$ has imaginary exponent $\nu$.

For any height $H$ on $C$ of dimension $n$, `Height.leviShift` is the complex linear map $s$ on the parameter space given by

$$ s(z)(Z)=\sum_{i=1}^n z_i H_{L,i}(\exp Z), $$

where $H_L$ is the group part of the height. The expression is real linear in $Z$ by continuity and additivity. Let $\tau_z$ be the simultaneous twist of the ordinary and twisted actions by $H$ at $z$. For every complex $z$ the restriction of the ordinary part of $\tau_z$ to the zero Levi equals the original restriction, and its split exponent is $\nu+s(z)$. The first assertion follows from the vanishing of $H_L$ on the zero Levi. The second comes from multiplying the two exponential characters.

For imaginary $t$, $\tau_t$ is unitary and $\nu+s(t)$ is imaginary. In the ordinary normalized induction with these data, every chart based at an ambient point $\delta$ admits a unique twisted intertwiner satisfying `IsTwistedInduction` for $\tau_t$. The induction assertion is restricted to imaginary parameters.
