# Proof of `SubquotientGlobalizationStatement`

Module: `Langlands.Representation.RealReductive.SubquotientGlobalizationProof`.

`subquotientGlobalization : SubquotientGlobalizationStatement` proves the statement of
`Langlands.Representation.RealReductive.SubquotientGlobalizationStatement` at all its universe
parameters: for an admissible Hilbert representation `π` on which `K = R.maximalCompact` acts
preserving the inner product, an injective intertwiner `i : W → H(π)` into its Harish-Chandra
module and a surjective intertwiner `q : W → X`, the `(𝔤_ℂ, K)`-module `X` is equivalent to the
Harish-Chandra module of an admissible Hilbert representation `π'` with the same property, on a
space in the universe of `π`.

Source: Wallach, *Real Reductive Groups I* (1988), 3.4.10–3.4.12, printed pp. 85–86, the closure
argument used in the proof of Theorem 3.8.3 (printed pp. 98–99). The proof does not use the
hypothesis that `R` is of inner type.

## The subquotient representation

The first part of the module works for any Hilbert representation `π` of a topological group `G`,
closed subspace `A` and subspace `B ≤ A` with an orthogonal projection, both invariant under every
`π(g)`. Write `P` for the orthogonal projection onto `Bᗮ` (`Bᗮ.starProjection`).

- `sub_starProjection_orthogonal_mem`: `y - P y ∈ B`.
- `starProjection_action_starProjection`: `P π(g) P = P π(g)`, since `π(g)` maps `y - P y ∈ B` into
  `B = ker P`.
- `starProjection_orthogonal_mem_inf`: `P` maps `A` into `A ⊓ Bᗮ`, as `P y = y - (y - P y)`.
- `subquotientAction`: the homomorphism `g ↦ (x ↦ P (π(g) x))` from `G` to the bounded operators
  on `A ⊓ Bᗮ`. It is multiplicative by `P π(g) P = P π(g)`, and `π(1) = 1` with `P x = x` on `Bᗮ`.
- `subquotient`: the Hilbert representation on `A ⊓ Bᗮ` with this action. The space is complete as a
  closed subspace (`A` is closed and so is `Bᗮ`), and the action is jointly continuous as the
  composition of `P` with the action of `π`.

The map `A ⊓ Bᗮ → A / B` induced by the inclusion is a `G`-equivariant isomorphism of vector
spaces, so `subquotient` realizes the quotient representation on `A / B`; the module does not
state this, and the proof below uses only the formulas above.

If moreover the operators of a subgroup `K` preserve the inner product:

- `action_mem_orthogonal`: `K` preserves `Bᗮ`. For `x ∈ Bᗮ` and `b ∈ B`,
  `⟪π(k) x, b⟫ = ⟪x, π(k⁻¹) b⟫ = 0`.
- `starProjection_action_compact`: `P π(k) = π(k) P`.
- `coe_subquotientAction_compact`: on `A ⊓ Bᗮ` the operator of `k ∈ K` in `subquotientAction` is
  `π(k)`.

Three lemmas on spans of families are used for `K`-finiteness: `span_range_comp_eq_map`,
`finiteDimensional_span_range_comp` and `finiteDimensional_span_range_comp_iff` (for an injective
linear map).

## Proof of the statement

Let `H(π)` be the Harish-Chandra space `harishChandraSpace R π.toFrechet` and `ι` its inclusion in
the space of `π`.

1. **The closures.** `U = i(W)` and `U₀ = i(ker q)` are subspaces of `H(π)` stable under `ρ` and
   `dπ`, because `i` and `q` are intertwiners. `A` and `B` are the closures of `ι U` and `ι U₀`, so
   `B ≤ A`. The hypothesis `Archimedean.IsAdmissible π.action K` is by definition admissibility of
   `π.toFrechet` in the form `IsAdmissibleLC`, so the Library gives:
   - `topologicalClosure_map_invariant` (module `HarishChandraClosure`; Knapp 1986, Theorem 8.9,
     printed p. 212): `A` and `B` are `G`-invariant;
   - `topologicalClosure_map_comap_eq` (module `AdmissibleFiniteVectorsSmoothProof`; Knapp 1986,
     Corollary 8.10, printed p. 212): `ι⁻¹ A = U` and `ι⁻¹ B = U₀`.

   `B` is closed, hence complete, and has an orthogonal projection.

2. **The representation `π'`** is `π.subquotient B A`, on `A ⊓ Bᗮ`. By
   `coe_subquotientAction_compact`, `K` acts on it as in `π`. Hence the inclusion of `A ⊓ Bᗮ` in
   the space of `π` is an injective `K`-intertwiner, and `π'` is admissible by
   `IsAdmissibleGKModule.of_injective` (module `Archimedean.RealGKSubmodule`). The operators of
   `K` preserve the inner product of `π'`, which is the restriction of the inner product of `π`.

3. **Harish-Chandra spaces.** For admissible representations, the Harish-Chandra space is the
   space of `K`-finite vectors (`harishChandraSpace_eq_kFiniteVectors`, module
   `AdmissibleKFiniteSmooth`). Since `K` acts on `A ⊓ Bᗮ` as in `π`, a vector of `A ⊓ Bᗮ` lies in
   `H(π')` exactly when it lies in `H(π)` (`finiteDimensional_span_range_comp_iff` for the
   inclusion). Since `P` commutes with `K`, `P` maps `H(π)` into `H(π)`
   (`finiteDimensional_span_range_comp`).

4. **The map `φ : W → H(π')`**, `φ w = P (ι (i w))`, is linear, with values in `A ⊓ Bᗮ` by
   `starProjection_orthogonal_mem_inf` and in `H(π')` by step 3.
   - `ker φ = ker q`. If `q w = 0` then `ι (i w) ∈ B`, so `P (ι (i w)) = 0`. Conversely, if
     `P (ι (i w)) = 0` then `ι (i w) = ι (i w) - P (ι (i w)) ∈ B`, so `i w ∈ ι⁻¹ B = U₀`; then
     `i w = i w'` with `q w' = 0`, and `w = w'` by injectivity of `i`.
   - `φ` is surjective. A vector `y` of `H(π')` lies in `A` and, by step 3, in `H(π)`; so it is
     in `ι⁻¹ A = U`, that is `y = ι (i w)` for some `w`, and `φ w = P y = y` because `y ∈ Bᗮ`.

5. **The equivalence.** `e : X ≃ H(π')` is the composition of the inverse of
   `X ≅ W / ker q`, the identification `W / ker q = W / ker φ`, and `W / ker φ ≅ H(π')`; it
   satisfies `e (q w) = φ w`. The actions `ρ'` and `dπ'` on `H(π')` are those of `X` transported
   along `e` (`Langlands.Clifford.transportRep` and `HarishChandraPair.transportLie`); they
   satisfy the `(𝔤_ℂ, K)`-module conditions by `HarishChandraPair.isGKModule_transport` (module
   `Archimedean.GKModuleTransport`), and `e` intertwines `X` with them by construction. From
   `e (q w) = φ w` and the intertwining properties of `q`:
   `ρ' k (φ w) = φ (W.compactAction k w)` and `dπ' Z (φ w) = φ (W.lieAction Z w)`.

6. **`(ρ', dπ')` is the Harish-Chandra module of `π'`** (`IsHarishChandraModuleOf`). Every vector of
   `H(π')` is some `φ w`.
   - `K`: `φ (W.compactAction k w) = P (ι (ρ k (i w))) = P (π(k) ι (i w)) = π(k) P (ι (i w))`,
     using that `i` intertwines, that `ρ` is the `K`-action of `π` on `H(π)`, and that `P`
     commutes with `K`; and `π(k)` is the operator of `k` in `π'` on `A ⊓ Bᗮ`.
   - Lie algebra: for `Y ∈ 𝔤`, the vector `v = ι (i w)` of `H(π)` is smooth, so its difference
     quotients `t⁻¹ (π(exp tY) v - v)` tend to `dπ(Y) v = ι (i (W.lieAction (1 ⊗ Y) w))`. Applying
     the continuous map `P` and `P π(g) P = P π(g)`, the difference quotients
     `t⁻¹ (P π(exp tY) P v - P v)` of `φ w` in `π'` tend to `φ (W.lieAction (1 ⊗ Y) w)`, in the
     space of `π` and hence in the subspace `A ⊓ Bᗮ`. So the derivative of `π'` at `φ w` along
     `Y` is `φ (W.lieAction (1 ⊗ Y) w) = dπ' (1 ⊗ Y) (φ w)`
     (`HasLieDerivativeFrechet.lieDerivativeFrechet_eq`).
   - The `(𝔤_ℂ, K)`-module condition is that of step 5.

With `π'`, `ρ'`, `dπ'`, admissibility (step 2), the unitarity of `K` (step 2) and `e` (step 5), the
statement holds.
