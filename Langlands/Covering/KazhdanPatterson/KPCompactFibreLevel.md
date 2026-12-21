# Compact induction at a fixed finite level

Let $\rho$ be a jointly continuous isometric action of the infinite parabolic on a Hilbert space $F$, trivial on the chosen section of the block height. Suppose a group $D$ acts isometrically on $F$ via $\sigma_a$ for each imaginary twist parameter $a$. These actions commute with $\rho$ and have the same restriction to a subgroup $U$ for every $a$.

`kpCompactFiniteAction` acts pointwise on the compact induction space. It preserves norms, and joint continuity in the parameter, group element and vector follows from the corresponding continuity on $F$. `kpLevelFibreAction` is the restriction of $\rho$ to $W = F^{\sigma_0(U)}$.

`exists_kpCompactFibreLevel` realizes the unitary induced actions for all twists on this common space. The parabolic modular character formula supplies the norm identity used in compact induction. Commutation on the fibre gives commutation on sections. Projecting section values orthogonally onto $W$ intertwines the parabolic actions and absorbs projection onto $U$-fixed sections. The normalized block orbit formula therefore takes values in the smaller fibre.

`exists_kpRapidFibreLevel` uses probability Haar measure on the standard compact and assumes $D$ second countable with continuous $U$-orbits on $F$. A countable dense subset of $U$ allows one to recover a fixed section almost everywhere from its projected values. This provides the return map for the normalized block smoothing theorem. Consequently the smoothed operators restricted to level $U$ have rapid Hilbert–Schmidt decay if $W$ is finite dimensional or satisfies the stated smoothing estimate on the kernel of the height. The full inducing space may be infinite dimensional.
