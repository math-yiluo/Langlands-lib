# The orbit decomposition and its irreducibility consequences

`CuspidalInduction.discreteOrbitDecomposition` proves [DiscreteOrbitDecompositionStatement](OrbitDecomposition.md). It first applies [separation by a gap on the arc](PointAssembly.md), then the [two direct-sum isomorphisms](OrbitAssembly.md) for separated families. The subrepresentation $W$ is the sum of the actual images inside $V$. All arguments below use the same arbitrary coefficient field.

`SeparatedFamily.generated_empty` computes the empty supremum as zero. In this case both direct sums are empty and the equivalences still apply. If $W$ is irreducible, it cannot be zero since its lattice of subrepresentations is nontrivial (`generated_nonempty`). For any nonzero $v\in W$, `generated_le_of_orbit` pulls a test subspace of $V$ back to $W$ and uses [span_range_orbit_eq_top](../OrbitSpan.lean). A subspace containing every $\pi(g)v$ must contain $W$.

* In `generated_single_orbit` take nonzero $v\in W_x$. If $y$ is outside the orbit, $\ker P_y$ contains the entire orbit of $v$, hence $W$. Since $P_y$ fixes its own image, this contradicts $P_y\ne0$.
* In `generated_fiber_simple` take a nonzero $G_x$-subrepresentation $U\le W_x$ and $0\ne v\in U$. Test with $P_x^{-1}(U)$, using the image of $U$ under inclusion in $V$. For $g\in G_x$ the projection fixes $\pi(g)v\in U$, and otherwise the projection kills it. Hence $P_x W\subseteq U$. This contains $W_x$ by idempotence, so $U=W_x$. Nontriviality follows from activity of $x$.

The generating one-orbit case in `orbit_consequences` has a different hypothesis. `orbit_injective` recovers each value on that orbit. Every active fiber lies in the image of the single [induced inclusion](Statement.lean) by `translate_in_image`. Generation makes the map surjective without irreducibility. No implication that the only orbit is finite, or that its fiber has finite dimension, is used.
