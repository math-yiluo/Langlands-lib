# Lifting families converging to `1` along surjections of profinite groups

Module `Langlands.GroupTheory.ProfiniteConvergentLift` (namespace `Langlands.ProP`). Here `G`
is a compact topological group with `ZeroDimensionalSpace G` (for example a profinite group;
Mathlib derives `ZeroDimensionalSpace` from compactness, the Hausdorff property and total
disconnectedness).

Families converging to `1` index the generators of free pro-`p` groups (Katz, *Local-to-global
extensions of representations of fundamental groups*, Ann. Inst. Fourier 36 (1986), (2.3.4),
p. 95). To produce such generators one lifts a family converging to `1` in a quotient; a lift
chosen element by element need not converge, and this module shows that a convergent lift
always exists.

## A separation lemma

`exists_openNormalSubgroup_sup_inf_le`: let `N` and `U` be closed subgroups of `G` and `W` an
open subset with `N ⊓ U ⊆ W`. Then there is an open normal subgroup `V` with
`(V ⊔ N) ⊓ U ⊆ W`.

Proof. The set `U \ W` is closed, hence compact, and misses `N`. For each of its points `g`,
`exists_openNormalSubgroup_notMem_sup` (module `Langlands.GroupTheory.ProPCharacters`) gives an
open normal `V` with `g ∉ V ⊔ N`. The complements of the open, hence closed, subgroups `V ⊔ N`
are open, cover `U \ W`, and form a directed family (replace `V₁`, `V₂` by `V₁ ⊓ V₂`); by
compactness one of them covers `U \ W`, which is the claim.

## Convergent lifts

`exists_lift_tendsto_one`: let `H` be a Hausdorff topological group and `φ : G →* H` a
continuous surjective homomorphism. For every family `z : I → H` with
`Tendsto z cofinite (𝓝 1)` there is `y : I → G` with `φ (y i) = z i` for all `i` and
`Tendsto y cofinite (𝓝 1)`.

Proof. Call a pair `(N, y)` admissible if `N` is a closed subgroup contained in `φ.ker`,
`φ ∘ y = z`, and every open subgroup containing `N` contains `y i` for all but finitely many
`i`. Say that `(N', y')` refines `(N, y)` if `N' ≤ N` and `(y i)⁻¹ * y' i ∈ N` for all `i`; this
relation is transitive. Zorn's lemma, in the form `exists_maximal_of_chains_bounded`, gives an
admissible pair `(N, y)` refined only by pairs that it refines back, once every chain is
bounded:

- The empty chain is bounded by `(φ.ker, s)` for a set-theoretic section `s` of `φ`. For an open
  subgroup `U ⊇ φ.ker`, the image `φ U` is compact, hence closed, and of finite index, hence
  open (`Subgroup.isOpen_of_isClosed_of_finiteIndex`); so `z i ∈ φ U`, and then `s i ∈ U`, for
  almost all `i`.
- A nonempty chain `c` is bounded by `(⨅ N_a, y₀)`, where `y₀ i` is a point of the intersection
  of the closed cosets `y_a i • N_a` over the chain. These cosets decrease along refinements,
  so the intersection is nonempty by compactness. If an open subgroup `U` contains `⨅ N_a`, the
  compact set `Uᶜ` is covered by the increasing open sets `N_aᶜ`, hence by one of them; then
  `N_a ≤ U`, and `y₀ i ∈ U` whenever `y_a i ∈ U`.

For the maximal pair `(N, y)` and an open normal subgroup `U`, put `y' i = y i * n` when some
`n ∈ N` has `y i * n ∈ U`, and `y' i = y i` otherwise. The pair `(N ⊓ U, y')` is admissible:
given an open subgroup `W ⊇ N ⊓ U`, the separation lemma gives `V` with `(V ⊔ N) ⊓ U ⊆ W`; almost
all `y i` lie in the open subgroup `V ⊔ N`, hence so do the `y' i`; and almost all `y i` lie in
the open subgroup `U ⊔ N = U N`, for which `y' i ∈ U` by construction. Since `(N ⊓ U, y')`
refines `(N, y)`, maximality gives `N ≤ N ⊓ U`, so `N ≤ U`. Hence every open normal subgroup
contains almost all `y i`; open normal subgroups form a basis of neighbourhoods of `1`
(`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`), so `y` tends to `1`.
