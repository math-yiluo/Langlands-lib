# Finite interpolation and tensor realization

The interpolation argument is an elementary consequence of compact support modulo the centre and a common open right stabilizer. It applies to the extended projection so that replacing a single coordinate is legitimate even off the height domain.

## Sampling one variable

`interpolate` treats functions $f_x$ in a submodule $E$ of functions on a group $P$. They are invariant under right multiplication by an open subgroup $U$, transform under specified left multipliers by fixed nonzero scalars, and vanish wherever no multiplier moves the argument into a fixed compact set $C$. Impose these three linear conditions inside $E$. On this subspace, evaluation at representatives $a_j$ of the classes in the image of $C$ in $P/U$ is injective. Indeed, a nonzero value gives a nonzero value in $C$ by equivariance, hence at its class representative by invariance. The image of $C$ is finite by discreteness. Apply a linear left inverse of evaluation to the coordinate vectors to obtain $\phi_j\in E$ with

$$
 f_x(y)=\sum_j f_x(a_j)\phi_j(y).
$$

This construction works even if evaluation has proper image, for example when the character imposes relations among the sampled values.

For `finite_expansion`, use `replaceAt` to vary the argument at one finite place. Pull back the open finite stabilizer from `Correction.full_right` along insertion at that place. The resulting invariance also gives local constancy. Central equivariance follows from `central_ins`. The common compact set is the projection of the topological support of the ambient test, using `Correction.full_support` and `move`. Thus the interpolation takes place inside the local component test space.

## Induction on the finite places

`interpolate_level` tracks a subset of the finite places of the level. Their coordinates and the whole infinite tuple still vary in the argument of the extended projection. All other finite coordinates in that argument are fixed, and the places already processed contribute local test factors. Removing a place from the subset uses `finite_expansion` and replaces that coordinate by each of the finitely many samples. Each summand adds its corresponding local factor. The range of the linear map `level` is closed under the resulting finite sum.

When the subset is empty, `pair_eq_of_coords` identifies the argument with the assembled infinite tuple paired with a single fixed finite part. `joint_test` supplies the entire archimedean factor. `elementary` uses `Pi.single` to put each test on the required label, forms the pure tensor, and computes its value by `level_tprod` and `LocalLabels.prod_blocks`.

`levelSlice_mem_range` starts this induction with all finite places of the level free and the point inserted by `ofPlaces`. Outside the level the coordinates are one. On the local height domain `Correction.full_eq` identifies the initial function with `Spectral.levelSlice`.
