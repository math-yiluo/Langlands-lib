# Common fixed vectors for two commuting sets in an irreducible unitary representation

Module `Langlands.Representation.Unitary.CommutingFixedVector`, namespace `Langlands.Analysis`.

Let `ρ` be a representation of a group `G` on a complex Hilbert space `E` whose operators preserve
the inner product, and let `T` be an irreducible closed invariant subspace
(`IsIrreducibleSubrepresentation ρ T`: `T` is closed, nonzero and invariant, and its only closed
invariant subspaces are `0` and `T`). If `G` is the set of products of two sets of mutually
commuting elements, then a nonzero vector of `T` fixed by part of the first set and a nonzero
vector of `T` fixed by part of the second set give one nonzero vector of `T` fixed by both parts.
In the Library this combines fixed vectors at different places of an adelic group, whose local
factors commute (see `Langlands.Global.exists_commonLevel` in `Langlands.Global.AdelicL2CommonLevel`).

| Declaration | Kind | Source |
| --- | --- | --- |
| `continuous_of_inner_map_map` | theorem (proved) | internal |
| `fixedIn` | definition | internal |
| `mem_fixedIn` | theorem (proved) | internal |
| `isClosed_fixedIn` | theorem (proved) | internal |
| `starProjection_map_of_invariant_of_inv_invariant` | theorem (proved) | internal |
| `exists_fixed_of_commuting` | theorem (proved) | internal; standard Hilbert space argument |

## Statements

Throughout, `E` is a complex inner product space, `ρ : Representation ℂ G E`, and `hρ` says that
every `ρ g` preserves the inner product: `⟪ρ g x, ρ g y⟫ = ⟪x, y⟫`.

- `continuous_of_inner_map_map ρ hρ g`: each `ρ g` is continuous, since it is the linear isometry
  `LinearMap.isometryOfInner (ρ g) (hρ g)`.
- `fixedIn ρ T K`, for a subspace `T` and a set `K ⊆ G`, is the subspace of the vectors `z ∈ T`
  with `ρ k z = z` for all `k ∈ K`; `mem_fixedIn` unfolds the membership (by `Iff.rfl`).
- `isClosed_fixedIn ρ hρ hT K`: if `T` is closed, so is `fixedIn ρ T K`. It is
  `T ∩ ⋂_{k ∈ K} {z | ρ k z = z}`, and each set in the intersection is closed by continuity of
  `ρ k`.
- `starProjection_map_of_invariant_of_inv_invariant ρ hρ V a ha ha' w`: if the closed subspace `V` (with an
  orthogonal projection `P = V.starProjection`) is invariant under `ρ a` and `ρ a⁻¹`, then
  `P (ρ a w) = ρ a (P w)`. Proof: `ρ a (P w) ∈ V`, and for `u ∈ V`,
  `⟪ρ a w − ρ a (P w), u⟫ = ⟪w − P w, ρ a⁻¹ u⟫ = 0` because `ρ a⁻¹ u ∈ V` and `w − P w ⊥ V`;
  the characterization `Submodule.eq_starProjection_of_mem_of_inner_eq_zero` concludes.
- `exists_fixed_of_commuting ρ hρ hcomm hgen hK₁ hK₂ hT hxT hx0 hx hyT hy0 hy`, for `E` complete:
  let `H₁, H₂ ⊆ G` with `a * b = b * a` for `a ∈ H₁`, `b ∈ H₂` (`hcomm`), such that every
  `g ∈ G` is a product `a * b` with `a ∈ H₁`, `b ∈ H₂` (`hgen`), and let `K₁ ⊆ H₁`, `K₂ ⊆ H₂`.
  If `T` is irreducible, `x ∈ T` is nonzero and fixed by `K₁`, and `y ∈ T` is nonzero and fixed by
  `K₂`, then some nonzero `z ∈ T` is fixed by every element of `K₁` and of `K₂`.

## Proof of `exists_fixed_of_commuting`

Let `V = fixedIn ρ T K₂`, closed by `isClosed_fixedIn`, hence complete, and `P` its orthogonal
projection.

1. *`V` is invariant under the elements commuting with `K₂`.* If `a` commutes with every
   `k ∈ K₂` and `z ∈ V`, then `ρ a z ∈ T` and `ρ k (ρ a z) = ρ a (ρ k z) = ρ a z`.
2. *`P` commutes with `ρ a` for `a ∈ H₁`.* Both `a` and `a⁻¹` commute with `K₂ ⊆ H₂`, so step 1
   and `starProjection_map_of_invariant_of_inv_invariant` apply.
3. Suppose, for contradiction, that no nonzero vector of `T` is fixed by `K₁` and `K₂`. For
   `b ∈ H₂` the vector `P (ρ b x)` lies in `V`, so it is in `T` and fixed by `K₂`; it is also
   fixed by every `k ∈ K₁`, since `ρ k (P (ρ b x)) = P (ρ k (ρ b x)) = P (ρ b (ρ k x)) = P (ρ b x)`
   by step 2, `k b = b k` and `ρ k x = x`. Hence `P (ρ b x) = 0` for every `b ∈ H₂`.
4. Writing any `g` as `a * b` with `a ∈ H₁`, `b ∈ H₂` (`hgen`), step 2 gives
   `P (ρ g x) = ρ a (P (ρ b x)) = 0` for every `g ∈ G`.
5. Let `W` be the subspace of the `w ∈ T` with `P (ρ g w) = 0` for all `g`. It is closed (an
   intersection of `T` with closed sets, by continuity of `P` and of each `ρ g`) and invariant
   (`P (ρ g (ρ h w)) = P (ρ (g h) w)`), and contained in `T`. By irreducibility `W = 0` or `W = T`.
   If `W = 0`, then `x ∈ W` by step 4 contradicts `x ≠ 0`. If `W = T`, then `y ∈ W`; but
   `y ∈ V`, so `P y = y` and, with `g = 1`, `y = P y = 0`, a contradiction.

## Provenance

The statement and its proof are internal to the Library: a standard argument with orthogonal
projections onto fixed-point subspaces, used for the passage from fixed vectors at single places
to fixed vectors under a product of local subgroups, as in the assembly of a common level in
`Langlands.Global.AdelicL2CommonLevel`. No literature result is used beyond the projection
theorem for closed subspaces of Hilbert spaces, from Mathlib.
