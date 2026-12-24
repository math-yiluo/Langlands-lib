# Selecting the rational orbit at each regular term

`Langlands.Endoscopy.Tempered.IncidentChoiceStatement` is a derived
consequence of a regular slice criterion for the orbital comparison in
[AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3), pp. 188–189.
It isolates the calculation needed for the coefficient at a distinguished
regular orbit.

Let a topological group act continuously on a vector space over a
nonarchimedean local field, commuting with the continuous scalar action.
Write $x_r$ for the representatives giving the regular orbital distributions
of a character germ, and $X_j$ for the representatives of a finite row $A$.
Fix $s\ne 0$ such that each $x_r$ is conjugate to its dilation by $s^2$.
Call $j$ incident at $r$ when $x_r$ belongs to the closure of
$$
\{s^{2n}g^{-1}\cdot X_j:n\in\mathbb N,\ g\in G\}.
$$

Assume there are fixed complex numbers $u_j$ such that for all $w,\Delta$,
the conditions $w_j=\Delta_r u_j$ on incident pairs imply `RegularSlices`
for $A$ with weights $w$, this germ, $s$ and $\Delta$.

Then each $r$ has exactly one incident index $J(r)$, and $u_{J(r)}\ne0$.
For arbitrary weights $w$ the regular slice identities hold with
$$
\Delta_r=w_{J(r)}/u_{J(r)}.
$$
In particular, exhibiting an incident representative with $w_j=u_j$
suffices to get coefficient one at the chosen orbit. Distinct regular
orbits need not be assigned distinct indices by this statement.
