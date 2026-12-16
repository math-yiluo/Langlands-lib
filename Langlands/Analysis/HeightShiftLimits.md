# Recovering one coefficient limit from translated sums

For a finite set $S$, varying exponent tuples $s_j(z)$ and coefficients $c_j(z)$, `HasHeightShiftLimits` means that for every real translation vector $y$ the sum

$$\sum_{j\in S} c_j(z)\exp(-\langle s_j(z),y\rangle)$$

has a complex limit along the specified filter. Suppose all $s_j$ converge to tuples $t_j$. `HasHeightShiftLimits.coefficient` shows that $c_i$ has a limit whenever $i\in S$ and $t_i$ differs from each other limiting tuple. The other tuples may coincide with one another.

The proof adapts the finite interpolation argument in `HeightShiftCharacters` to moving exponents. For $k\ne i$, choose a character $\chi_y$ separating $t_i$ from $t_k$. From the sum at $y+v$ subtract the sum at $v$ multiplied by $\chi_y(s_k(z))$. Both expressions converge. By the character addition law the new coefficient at $j$ is

$$c_j(z)\big(\chi_y(s_j(z))-\chi_y(s_k(z))\big).$$

The term at $k$ vanishes identically. Induction on the remaining set gives a limit of the new coefficient at $i$, and its multiplier has a nonzero limit, so division gives convergence of $c_i$. For a singleton set use the translation zero. This argument permits passage from limits of full translated Weyl sums to individual limits away from collisions, without an a priori bound on individual coefficients.
