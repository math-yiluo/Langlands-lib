# Countable dimension of admissible representations

`Langlands.admissibleCountableDimension` proves
`Langlands.AdmissibleCountableDimensionStatement`. Let $G$ be a first-countable,
Hausdorff, locally compact, totally disconnected topological group. If $\rho$ is
an admissible complex representation of $G$ on $V$, then its algebraic dimension
satisfies `Module.rank ℂ V ≤ Cardinal.aleph0`.

## Choosing open subgroups

First countability gives a decreasing neighbourhood basis $(N_n)_{n\in\mathbb N}$
at the identity by `Filter.exists_antitone_basis`.
`Langlands.Topology.isLocallyProfinite_of_mathlib` supplies the hypotheses of
`Langlands.Topology.LocallyProfiniteProof.vanDantzig`. For each $n$, choose an
open subgroup $K_n \subseteq N_n$ using this theorem. Every open subgroup $U$
contains some $N_n$ and hence the corresponding $K_n$. The proof uses only this
containment property of the $K_n$.

## Constructing a countable spanning set

By `Langlands.IsAdmissible`, each `fixedVectors ρ (K n).toSubgroup` is finitely
generated. Using `Module.Finite.iff_fg`, choose a finite set $t_n \subseteq V$
whose span is $V^{K_n}$. Their union $S = \bigcup_n t_n$ is countable by
`Set.countable_iUnion`.

For any $v \in V$, smoothness gives an open subgroup $U$ fixing $v$. Choose $n$
with $K_n \subseteq U$. By `Representation.mem_invariants`, each element of
$K_n$ fixes $v$ because it belongs to $U$. Thus $v$ lies in the span of $t_n$,
and `Submodule.span_mono` puts it in the span of $S$. This proves
`Submodule.span ℂ S = ⊤`.

Finally `rank_top`, `rank_span_le` and `Cardinal.mk_le_aleph0_iff` give
$$
\dim_{\mathbb C} V = \dim_{\mathbb C} \operatorname{span}(S)
\le |S| \le \aleph_0.
$$
