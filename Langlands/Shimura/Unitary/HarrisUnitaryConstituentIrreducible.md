# Irreducibility of the compact-finite constituents

Module `Langlands.Shimura.Unitary.HarrisUnitaryConstituentIrreducible` (namespace
`Langlands.Shimura`) proves that the compact-finite constituent of a topologically irreducible
closed invariant subspace of `L²(Δ \ G¹)` is an irreducible `(𝔤, K)`-module, provided its image is
dense in the subspace. It then derives `HarrisUnitaryHarishChandraStatement` from
`HarrisUnitaryConstituentDenseStatement` (`harrisUnitaryHarishChandra_of_dense`).

## Setting

The notation is that of `HarrisUnitaryConstituentClosure`: `0 < n`, `Q = Δ \ G¹` compact, `π` a
Lie action differentiating right translation, `L` a square-integrable realization with embedding
`ι = L.smoothEmbedding` and right regular representation `R = L.rightAction`, `H` a nonzero
closed invariant subspace whose only closed invariant subspaces are `0` and `H`,
`V = harrisUnitaryConstituent L H`. The density hypothesis is
`H ≤ (V.map ι).topologicalClosure`. For a subspace `M ≤ V` stable under `K` and `π`, `W` is the
closure of `ι(M)` and `P` the orthogonal projection onto `W`.

## Abstract lemmas

For a linear map `ι : E → F` into a complex inner product space:

- `inner_starProjection_skew_add`: let `T` be skew (`⟪ι (T f), ι g⟫ = -⟪ι f, ι (T g)⟫`), `M` a
  `T`-stable subspace and `P` the projection onto the closure of `ι(M)`. If `P ι f = ι a` and
  `P ι g = ι b` with `a, b ∈ M`, then `⟪P ι (T f), ι g⟫ + ⟪P ι f, ι (T g)⟫ = 0`. Both terms
  equal `∓⟪ι a, ι (T b)⟫`: move `P` across the inner product, use skewness, and use that
  `ι (T a)` and `ι (T b)` lie in the closure and are fixed by `P`.
- `inner_add_eq_zero_of_graph_approx`: if the form
  `(f, g) ↦ ⟪P ι (T f), ι g⟫ + ⟪P ι f, ι (T g)⟫` (for a bounded `P`) vanishes on `V × V`, and
  every element of `S` is a limit of elements of `V` with `‖ι z - ι v‖ ≤ ε` and
  `‖ι (T z) - ι (T v)‖ ≤ ε`, then it vanishes on `S × S`. Choose approximating sequences with
  errors `1/(j + 1)` and pass to the limit with the continuity of `P` and of the inner product.
- `starProjection_apply_comm_of_inner`: let `U` be an inner-product-preserving bounded operator
  with right inverse `U'`, both preserving a subspace `H`, and `P` the projection onto `W ≤ H`.
  If `⟪P (U a), U b⟫ = ⟪P a, b⟫` for `a, b` in a set `A` with `H ⊆ closure A`, then
  `P (U x) = U (P x)` for `x ∈ H`. The identity extends to `closure A` in each variable
  (`Set.EqOn.closure`). For `z = P (U x) - U (P x) ∈ H` and `y = U' z`,
  `⟪z, z⟫ = ⟪P (U x), U y⟫ - ⟪U (P x), U y⟫ = ⟪P x, y⟫ - ⟪P x, y⟫ = 0`.

## Integration along one-parameter subgroups

`inner_rightAction_realCurve_eq`: let `X` be in the real form, `c(t)` the one-parameter subgroup
`harrisUnitaryRealCurve X`, and `P` a bounded operator with
`⟪P ι (π X f), ι g⟫ + ⟪P ι f, ι (π X g)⟫ = 0` for all smooth `f, g` with class in `H`. Then
`φ(t) = ⟪P R(c t) ι f, R(c t) ι g⟫` is constant, equal to `⟪P ι f, ι g⟫`. For each `s`, put
`f_s = R(c s) f` and `g_s = R(c s) g`, smooth with class in `H` (`smoothEmbedding_equivariant`).
Since `c(s + t) = c(t) c(s)` (`harrisUnitaryRealCurve_add`), the slope
`t⁻¹ (φ(s + t) - φ(s))` equals
`⟪P (t⁻¹ (R(c t) ι f_s - ι f_s)), R(c t) ι g_s⟫ + ⟪P ι f_s, t⁻¹ (R(c t) ι g_s - ι g_s)⟫`.
As `t → 0` this tends to `⟪P ι (π X f_s), ι g_s⟫ + ⟪P ι f_s, ι (π X g_s)⟫ = 0`, by the
square-mean derivative `tendsto_rightAction_slope` and continuity of the orbit
(`L.orbit_continuous`). So `φ` has derivative `0` everywhere and is constant
(`is_const_of_deriv_eq_zero`).

## Invariance of the closure

- `inner_starProjection_lie_add_eq_zero` (**weak Lie relation**): for `Y` in the real Lie model
  and all smooth `f, g` with class in `H`,
  `⟪P ι (π Y f), ι g⟫ + ⟪P ι f, ι (π Y g)⟫ = 0`, where `π Y` is `π` of the inclusion of `Y`.
  On `V × V` this is `inner_starProjection_skew_add`, with the hypotheses supplied by the closure
  recovery `starProjection_closure_map_mem`. It extends to all smooth functions with class in
  `H` by `inner_add_eq_zero_of_graph_approx`. The approximations come from
  `exists_constituent_graph_approx` with `η = ε / (C + 1)` and the bound
  `‖ι (D_Y h)‖² ≤ C ∑_k ‖ι (D_{Y_k} h)‖²` of `exists_norm_realRightAction_sq_le`; note
  `C η² ≤ ε²`.
- `rightAction_exp_mem_closure`: `R(exp(t Y))` maps `W` into `W`. By the two previous results
  and `starProjection_apply_comm_of_inner`, applied with `U = R(c t)`, `U' = R(c(-t))` and `A`
  the classes of smooth functions in `H`, `P` commutes with `R(c t)` on `H`. Here
  `c(t) = harrisUnitaryExp (t • Y)`, and `H ⊆ closure A` by the density hypothesis. For
  `w ∈ W ≤ H`, `R(c t) w = R(c t) (P w) = P (R(c t) w) ∈ W`.
- `rightAction_mem_closure`: `R(g)` maps `W` into `W` for every `g ∈ G¹`. The elements `g` with
  `R(g) W ⊆ W` and `R(g⁻¹) W ⊆ W` form a subgroup. It contains `K`, since `ι(M)` is `K`-stable
  and `R(k)` is continuous. It contains every `harrisUnitaryExp Y`, by the previous result at
  `t = 1` and `t = -1`, because `c(-1) = c(1)⁻¹`. By `harrisUnitaryGroup_eq_top_of_compact_exp`
  it is the whole group.

## Main results

- `isIrreducibleGKModule_harrisUnitaryConstituent_of_dense`: under the density hypothesis the
  constituent, with the restricted compact action `harrisUnitaryRestrictCompact` and the
  restricted Lie action `BGChase.restrictLie π`, satisfies `IsIrreducibleGKModule`.
  *Nontrivial:* if the constituent were zero, the closure of its image would be `0` and the
  density hypothesis would give `H = 0`. *Irreducible:* let `W'` be a subspace of the constituent
  stable under both actions, and `M ≤ V` its image in `S∞`, stable under `K` and `π`. The
  closure `W` of `ι(M)` is closed, contained in `H` and invariant under `R`. So by hypothesis
  `W = 0` or `W = H`. If `W = 0`, then `ι m = 0` for every `m ∈ M`, and `W' = 0` because `ι` is
  injective. If `W = H`, then for `v ∈ V` the class `ι v` lies in `W` and is fixed by `P`, so
  `ι v ∈ ι(M)` by closure recovery, and `v ∈ W'`.
- `harrisUnitaryHarishChandra_of_dense n I d`: `HarrisUnitaryConstituentDenseStatement n I d`
  implies `HarrisUnitaryHarishChandraStatement n I d`. Given `1 < n` and the data of the target
  statement, the constituent is irreducible by the previous theorem, applied with the density
  statement, and admissible by `isAdmissibleGKModule_harrisUnitaryConstituent`.

## Source and provenance

The statement is Harish-Chandra's: N. Wallach, *Real reductive groups I*, Pure and Applied
Mathematics 132, Academic Press, 1988, Theorem 3.4.11, printed pp. 85–86. A unitary
representation is irreducible if and only if its `(𝔤, K)`-module of smooth `K`-finite vectors
is irreducible. Wallach shows that a nonzero `(𝔤, K)`-submodule of `H_K` is all of `H_K`. He uses
analyticity of `K`-finite vectors (Theorem 3.4.9) with Proposition 1.6.6, printed p. 34, to get
`G⁰`-invariance of its closure, `G = K G⁰`, and admissibility (Theorem 3.4.10). The Lean proof
is derived for the Library and follows a different route. It integrates a weak form of the Lie
relation along one-parameter subgroups, which needs only first derivatives in the square mean.
It recovers the submodule from its closure through the finite-dimensional polynomial kernels of
the elliptic operator (`HarrisUnitaryConstituentClosure`). The density of the constituent
(Wallach §3.3.5, printed p. 81) enters as the hypothesis `HarrisUnitaryConstituentDenseStatement`.
