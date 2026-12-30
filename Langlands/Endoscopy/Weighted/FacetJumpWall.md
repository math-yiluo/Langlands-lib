# Detecting a wall from a depth-zero Lie jump

`LieFiltrationData.exists_zero_root_of_jump` is the apartment calculation used to find a reflection on a prescribed relative root ray. Suppose a vector of relative weight $\alpha$ belongs to the lattice at depth zero at $x$ and to none of the lattices of strictly positive rational depth. Choose a generic cocharacter positive on $\alpha$. The apartment axioms give an indivisible root $a$ with $\alpha=a$ or $\alpha=2a$. The conclusion is that the valuation at $x$ takes the value zero on a root group for $a$ or $2a$.

The proof uses `mem_rootBlockLie_of_mem_lieFiltration` to place the vector inside the single integral block of $a$ and its possible double. This keeps the two roots together even when the filtration does not come with projections onto the individual weights.

For a root $b$ in this block, each affine root $\psi$ of derivative $b$ contributing to depth zero has $\psi(x)\geq 0$. If equality holds, the defining noncontainment for affine roots gives an element in the affine root group outside the product of its strictly deeper subgroup with the double root group. Its value must be exactly zero, since every element of strictly larger value is already in the first factor. Otherwise the corresponding Lie lattice contributes at positive depth $\psi(x)$.

In the absence of a zero value for either root, the whole block therefore lies in the plus lattice at zero. The family of lattices at strictly positive real depths is directed under inclusion by taking the smaller depth. Membership in its supremum gives membership at one such depth, hence also at a smaller positive rational depth by antitonicity. This contradicts the assumed jump.
