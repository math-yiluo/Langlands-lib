# Parabolic and zero Levi subgroups on the identity component

For a parabolic pair `P` on `G`, `P.componentPair` uses the same split
subspace and regular element on `H = G⁰`. This reverses the construction
`ambientParabolicPair` of `IdentityComponentParabolic`. It provides the
subgroup comparisons needed to restrict normalized induction to `H`.

The Lie algebra is unchanged, so the restricted root spaces, positive roots
and half-sum with multiplicities agree. The split exponential on `H` maps
to that on `G`. The centralizer of the split part is given by the same
adjoint equations. The nilradical subgroup maps onto the full one by
`map_identityComponent_nilradicalSubgroup`. In particular the latter lies
in `H`. The decomposition into a Levi element and a nilradical element
now identifies the inducing subgroup on `H` with its intersection with `H`
and shows compatibility of the Levi projections.

For the zero Levi, restriction of continuous real characters gives the
inclusion into the full zero Levi. Splitting a centralizer element on `H`
as a zero Levi element times a split exponential therefore also gives its
splitting on `G`. Uniqueness of the split coordinate proves the reverse
inclusion on `H`. Thus the zero Levi for the component pair equals `M ∩ H`,
where `M` is the original zero Levi. This intersection may itself have
several components.

For a group of inner type, `exists_identityCompact_mul_zeroLevi` proves
`K = (K ∩ H)(K ∩ M)` for the maximal compact subgroup `K`. Given `k ∈ K`,
the compact elements `b` with `k b⁻¹ ∈ H` form a nonempty open set. By
`ae_compact_mem_range_oppositeCellMap` it contains `b` represented modulo
the inducing subgroup by an opposite nilradical element `n`. The element
`k b⁻¹ n` belongs to `H`. Factor it there using `exists_compact_mul_inducing`.
Its compact factor `c` satisfies `c⁻¹ k ∈ K` and `c⁻¹ k` is in the inducing
subgroup, hence in `M` by `mem_zeroLeviSubgroup_of_mem_inducing`.
