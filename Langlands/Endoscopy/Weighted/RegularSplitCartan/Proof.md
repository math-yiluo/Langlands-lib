# A regular vector in the split Cartan

`Langlands.Endoscopy.Weighted.regularSplitCartan` proves
`RegularSplitCartanStatement`. This is the linear algebra argument for the
split values described in [Regular split Cartan values for prescribed jets](../RegularSplitCartan.md).

Let $P$ be the integral root datum and $k$ a field with $2\ne 0$. For
each root index $i$, evaluate `rootDifferential k P i` on the tensor of
$1$ with the corresponding coroot. By `LinearMap.liftBaseChange_tmul`,
writing $\iota\colon\mathbb Z\to k$ for the canonical map, the result is

$$
1\cdot \iota\bigl(\langle\alpha_i,\alpha_i^\vee\rangle\bigr)
=2\in k,
$$

where the equality uses `P.root_coroot_two` and preservation of $2$ by
the ring map. A zero linear map would give zero on this tensor, so the
differential is nonzero. This argument also works for infinite fields.

Now suppose $k$ is finite and $|I|<|k|$. Since the cocharacter lattice
$Y$ is finitely generated over $\mathbb Z$, `Module.Finite.base_change`
makes $k\otimes_{\mathbb Z}Y$ finite-dimensional over $k$. Apply
[`finiteFieldAvoidance`](../FiniteFieldAvoidanceProof.md) to this space and the family of root
differentials just shown to be nonzero. The resulting vector has nonzero
value under every root, exactly `IsRegularSplitCartan`. We use the full
index set $I$, so coincident kernels require no separate count. The same
argument covers an empty root family.
