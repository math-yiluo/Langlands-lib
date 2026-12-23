# Double zeros on equality walls

For a finite family $J$ of coordinate pairs, `HasSymmetricWallZeros J f U`
requires that no reversed pair is listed, that $f$ vanishes where the coordinates of a
listed pair coincide in $U$, and that swapping the entries
of any listed pair preserves the value at each point of $U$. Here the
vanishing condition is imposed separately for every pair. The swapped point
may lie outside $U$, since $f$ is defined on the ambient space.

If $U$ is open and $f$ is holomorphic there, `exists_quotient` factors $f$
as a holomorphic function times
$\left(\prod_{(i,j)\in J}(z_i-z_j)\right)^2$ on $U$. This strengthens
single hyperplane division for symmetric numerators in the residual
spectrum calculation. First apply simultaneous division to all the walls.
On a wall away from all the others, multiply the quotient by the other
factors. This gives a continuous quotient by just $z_i-z_j$. Perturb one
coordinate and compare with the transposed point. The two quotients are
negatives of one another and tend to the same limit, hence vanish in the
limit. The other factors are nonzero there. The generic hyperplane division
theorem now supplies the second division on all of $U$.

At a point $s\in U$ on every listed wall, `local_bound` bounds $|f(z)|$
near $s$ by a constant times $\|z-s\|^{2|J|}$. The quotient is locally
bounded and each individual difference is at most $2\|z-s\|$ in modulus.
