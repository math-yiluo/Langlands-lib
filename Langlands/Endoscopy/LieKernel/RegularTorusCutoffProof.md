# One cutoff for nearby regular centralizers

`Langlands.Endoscopy.LieKernel.regularTorusCutoff` proves `RegularTorusCutoffStatement` from `OrbitDensityBoundReduction`. For a regular $x$ it chooses a neighbourhood $U$ and a constant $c\ge1$ before the radius $R\ge1$ is specified. For each radius the same continuous compactly supported weight $w_R$ has integral one on every fibre $T_y g$ with $y\in U$ regular and $h(g)\le R$. Here $T_y$ is the rational stabilizer of $y$ and $h$ is the residue-normalized rational matrix height. The proof uses the exponent $n=1$ for both bounds.

## The fixed torus

Write $T=T_x$ and $E=\overline F$. By regularity the Lie-element centralizer is represented by a maximal torus. `CartansProof.torus_eq_range` lifts each element of $T$ to a rational point of this torus. In characteristic zero $E$ is a separable closure, so the base-changed torus splits. The character diagonalization theorem for a split torus gives a single change of basis $Q$ over $E$. Evaluating on the base-changed lifts and using naturality of base change gives diagonal entries in $E^\times$ for every element of $T$ (`diagonalize`).

Use the extension of the normalized absolute value given in `TorusMatrixFrame`. The map on matrices obtained by base change of sections is entrywise scalar extension (`extended_entry`). The scalar map is continuous since distances are computed by the continuous residue-normalized absolute value of a difference. Matrix entries on rational points are continuous, so the extended matrix map is continuous. The entries of each matrix and of its inverse preserve their absolute values, proving `extended_height`.

By `matrix_frame` this action in the chosen basis has the estimates of `TorusBlockProfile` and acts by small perturbations near the identity. The rational point group admits an open subgroup $K$ inside this neighbourhood intersected with `rationalHeightSubgroup`. The latter has height zero by invariance of height under multiplication by its members. This construction of $K$ in `regular_frame` uses only the fixed representation and $x$.

The height satisfies the length inequalities and has compact balls by closedness of the representation. The stabilizer is closed by `RationalLie.stabilizerStatement`. Apply `Frame.cutoff` of `TorusProfileCutoff` with the given Haar measure on $T$. It constructs the normalized indicator of a compact open set using logarithmic sizes of blocks in the image of a unit ball. On each required fibre the set corresponds to one coset of the compact open kernel of the logarithmic weights. The resulting weights satisfy the two bounds and are all invariant under left multiplication by $K$.

## Moving the centralizer

`nearby` applies `RegularLocal.exists_good_nhds` to obtain a neighbourhood $M$ of $x$ in which points of the Lie centralizer $\mathfrak t_x$ have stabilizer $T$. The nonzero Lie discriminant gives

$$
\mathfrak t_x+\operatorname{im}(\operatorname{ad} x)=\mathfrak g.
$$

Consequently `RationalLie.adjointSlice_nhds_one` with the prescribed identity neighbourhood $K$ shows that points $k\cdot v$ with $k\in K$ and $v\in M\cap\mathfrak t_x$ fill a neighbourhood of $x$. Their stabilizers are $kTk^{-1}$. The proof takes $U$ to be the set of all $y$ for which some such $k\in K$ carries $T$ to $T_y$. In particular $U$ is independent of $R$.

For regular $y\in U$ choose such a $k$. Coherence equates the pushforward of the specified measure on $T$ under conjugation by $k$ with the pushforward of the specified measure on $T_y$ under inclusion. Apply this identity to the continuous function $z\mapsto w_R(zg)$. The change of variables in `transport` and left $K$-invariance give

$$
\int_{T_y} w_R(tg)\,d\mu_y(t)
=\int_T w_R(ktk^{-1}g)\,d\mu_x(t)
=\int_T w_R(t(k^{-1}g))\,d\mu_x(t).
$$

Finally $h(k^{-1}g)\le h(k)+h(g)\le R$, so the last integral is one by the fixed-torus construction. Coherence preserves the normalization exactly.
