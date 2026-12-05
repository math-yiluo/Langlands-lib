# Semisimplicity from a definite form on which the group acts by similitudes

Let `ρ` be a representation of a group `G` on a complex vector space `V`,
and let `B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` be a sesquilinear form with the
following properties.

- `B` is definite: `B v v = 0` implies `v = 0`.
- Every `g ∈ G` acts by similitudes: for all `v, w` there is a scalar
  `c` with `B (ρ g v) (ρ g w) = c · B v w`. The scalar may depend on
  `g`, `v` and `w`; the proof only needs that `ρ g` maps
  `B`-orthogonal pairs to orthogonal pairs.

Let `𝒦` be a family of subgroups of `G` with two properties. Every
vector is fixed by some member of `𝒦`. Any two members `K, L` contain
a third member `K'` that is normalized by `K`. If `V` is covered by
`G`-stable subspaces `M i` such that `M i ⊓ V^K` is finite-dimensional
for every `i` and every `K ∈ 𝒦`, then `ρ` is semisimple
(`isSemisimpleRepresentation_of_similitudeForm`, conclusion
`Representation.IsSemisimpleRepresentation ρ`).

This is the algebraic core of the standard argument that an admissible
smooth representation of a totally disconnected group carrying an
invariant positive definite Hermitian form is semisimple: orthogonal
complements of subrepresentations are again subrepresentations, and
admissibility makes the orthogonal projections exist. Here the form
need not be Hermitian or invariant, only definite and preserved up to
similitude. Admissibility is replaced by the finite-dimensionality of
the fixed vectors in each piece `M i`, and the family `𝒦` replaces a
basis of compact open subgroups.

## Lemmas

- `apply_mem_orth`: if `g` acts by similitudes and `g⁻¹` preserves a
  subspace `U`, then `g` preserves the left orthogonal `orth B U`.
- `sup_orth_inf_eq`: for a `G`-stable subspace `N` with
  finite-dimensional `K`-fixed vectors for every `K ∈ 𝒦`, and a
  `G`-stable `W ≤ N`, `W ⊔ (orth B W ⊓ N) = N`.

## Proof

**`sup_orth_inf_eq`.** Let `x ∈ N`, fixed by `K ∈ 𝒦`. Put
`X = W ⊓ N ⊓ V^K`. This space is finite-dimensional, so the definite
form gives an orthogonal projection `p = orthProj B hB X x` with
`x − p ⊥ X`. Both `x` and `p` are `K`-fixed and lie in `N`. It remains
to show `B (x − p) w = 0` for every `w ∈ W`. Let `w` be fixed by
`L ∈ 𝒦`, and choose `K' ≤ K ⊓ L` in `𝒦` normalized by `K`. Put
`X' = W ⊓ N ⊓ V^{K'}`. Then `w ∈ X'`, and `X'` is finite-dimensional
and stable under `K`, because `K` normalizes `K'`. Let `p'` be the
orthogonal projection of `x − p` onto `X'`. Elements of `K` fix `x − p`,
preserve `X'` and preserve orthogonality to `X'` (`apply_mem_orth`). By
uniqueness of orthogonal projections (`orthProj_unique`), `p'` is
`K`-fixed. So `p' ∈ X`, hence `B (x − p) p' = 0`. Together with
`B (x − p − p') p' = 0`, this gives `B p' p' = 0`, so `p' = 0` by
definiteness. Hence `x − p ⊥ X'`, and in particular `x − p ⊥ w`.

**`isSemisimpleRepresentation_of_similitudeForm`.** By
`Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule`
it suffices to show that the module over the monoid algebra `ℂ[G]` is
semisimple. That module is the sum of the submodules `M i`
(`isSemisimpleModule_of_isSemisimpleModule_submodule'`). Each `M i` is
a semisimple module because its lattice of submodules is complemented.
A subrepresentation `S ≤ M i` has the complement `orth B S ⊓ M i`. That
complement is `G`-stable by `apply_mem_orth`. It meets `S` trivially by
definiteness (`inf_orth_eq_bot`), and it spans `M i` together with `S`
by `sup_orth_inf_eq`.
