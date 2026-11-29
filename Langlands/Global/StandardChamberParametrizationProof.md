# The chambers of `𝔞_P` and the Weyl sets: the proof

Module `Langlands.Global.StandardChamberParametrizationProof`, namespace `Langlands.Global`.

The module proves `standardChamberParametrization : StandardChamberParametrizationStatement`.
The statement is in `Langlands.Global.LocalWavePacketMainTermChamberStatement` and is not
changed here. It is Arthur's parametrization of the chambers of `𝔞_P` by the Weyl sets
`Ω(P, S) = W(𝔞_P, 𝔞_S)`, with their simple roots, walls and the positive orthogonal set
`Y_Q = s⁻¹(T_S)`. Sources: J. Arthur, *On a family of distributions obtained from Eisenstein
series II: Explicit formulas*, Amer. J. Math. 104 (1982), §§1–2, pp. 1292–1298 (registered as
`arthur-1982-eisenstein-distributions-II`), and E. Lapid, 2011, §7, (15), p. 326, and §8, p. 328
(registered as `lapid-2011-asymptotic-inner-product-truncated-eisenstein`).

Clause 5 concerns the unshifted points `Y_Q = σ⁻¹(T_S)`, with `T_S` the orthogonal projection
of `T` to `𝔞_S`. The target statement requires these points, and the proof works with them
throughout. Arthur's `Y_Q(T)` (p. 1295) is instead the projection to `𝔞_M` of the affine point
`t⁻¹(T − T_0) + T_0`. Lapid's (15) (§7, p. 326) is a uniform lower bound `⟨α, Y_Q(T)⟩ ≥ c‖T‖`
for these affine points, `α ∈ Δ_Q` and `T` in a cone `C` as in his Theorem 1. The proof does not
prove (15). It proves the pointwise estimate `α(T) ≤ ⟪σ⁻¹(α_S), Y_Q⟫` for the unshifted points,
the estimate on which (15) rests.

The Lean proof does not follow these texts line by line. It reduces the statement to Euclidean
chamber geometry, which it does not prove itself. That geometry is in three modules:

- `Langlands.LinearAlgebra.GMFamilySimpleRootFaces`: faces `IsSimpleFacePoint R h₀ S` of the
  closed chamber;
- `Langlands.LinearAlgebra.GMFamilyCoxeterChambers`: for a Coxeter group of reflections, a point
  and a translate both in the closed chamber are equal, every point has a translate in the closed
  chamber (for a finite group whose simple reflections are those of all simple roots), and the
  comparison `⟪w H, z⟫ ≤ ⟪H, z⟫` on the closed chamber;
- `Langlands.LinearAlgebra.GMFamilyWeylChambers`: the chambers of a standard Levi space
  `(span ℝ J)ᗮ` are the images `w⁻¹ x` of face points `x` of type `S`, where `w` maps `J` onto
  `S` (`IsSimpleRootRealization`).

Two modules supply the group-theoretic input:

- `Langlands.Global.StandardChamberEuclideanModel`: the action `weylIsometry` of the relative
  Weyl group on `E`, and the transfer of roots, coroots, simple roots and the Coxeter system to
  `E`;
- `Langlands.Global.StandardChamberWeylRealization`: the elements of `Ω(P_J, P_S)` are exactly
  the actions of the Weyl elements `u` that map `J` onto `S`.

This file links those modules to the parameter maps `σ`, and to their transposes, that the
statement uses.

## Riesz vectors of real characters

Fix a torus `T` and a linear isomorphism `eV : V T = 𝔞_0 ≃ E` onto a Euclidean space.

- `characterRieszVector eV μ` (a definition internal to the Library) is the vector of `E` that
  represents `μ ∈ 𝔞_0^* = Vstar T` for the inner product:
  `⟪characterRieszVector eV μ, x⟫ = ⟨μ, eV⁻¹ x⟩` (`inner_characterRieszVector`). It is defined
  by `InnerProductSpace.toDual`. For an integral character `χ` it is the Library's
  `rootVectorIn eV χ`, the Riesz vector of `1 ⊗ χ` (`rootVectorIn_eq_characterRieszVector`).
  When `T` is split, the pairing `pair T` is perfect (`isPerfPair_of_isSplitTorus`), so `μ` is
  determined by its Riesz vector (`characterRieszVector_injective`).
- Equivariance. Assume that `act` is an action of the relative Weyl group on `E` with
  `act w (eV x) = eV (w x)` (hypothesis `hact`; in the proof, `act = weylIsometry`). Then
  `characterRieszVector_relativeWeyl` gives `ρ(w μ) = act w (ρ μ)`, and
  `rootVectorIn_relativeWeylCharacterAction_eq_act` gives the same for roots. The proof pairs
  both sides with `x`, moves `act w` to `act w⁻¹` on the other side, and uses the
  contragredience `⟨w μ, w x⟩ = ⟨μ, x⟩` (the Library's `RealTorusSpace.pair_relativeWeyl`).
  Consequences:
  - `act_mem_of_mem_rootVectors`: the action permutes the Riesz vectors of the relative roots,
    by the Library's `relativeWeylRootPermutation`.
  - `isSimpleRootRealization_image`: if `u` maps `J` into `S` and `u⁻¹` maps `S` into `J`,
    then `act u` realizes `rootVectorIn eV '' J → rootVectorIn eV '' S`.
  - `forall_mem_of_isSimpleRootRealization` is the converse; it uses injectivity of
    `rootVectorIn` for split `T` (`rootVectorIn_injective`).
- `symm_act_apply` and `relativeWeylRealCharacterAction_inv_apply_apply` are the action
  identities used along the way.

## Transposes of parameter maps

Let `J, S` be sets of characters and `σ : 𝔞_J^* → 𝔞_S^*` a real parameter map. Suppose that
`σ` is realized by `u`, that is, `σ(y)|_T = u · (y|_T)` (hypothesis `hσ`), and that `act u`
realizes `r(J) → r(S)` (hypothesis `hw`, with `r = rootVectorIn eV`).

- `standardChamberSpace_eq`: `𝔞_S = standardChamberSpace eV S` equals
  `(span ℝ (r '' S))ᗮ`. A vector `eV v` is orthogonal to `r α` exactly when `α(v) = 0`
  (`inner_rootVectorIn`, `mem_orthogonal_span_iff`).
- `isParameterTranspose_iff`: for `h ∈ 𝔞_J` and `hS ∈ 𝔞_S`,
  `IsParameterTranspose i ν eV J S σ h hS ↔ h = act u⁻¹ hS`. Proof: by `hσ` and equivariance,
  `⟨σ(y)|_T, eV⁻¹ hS⟩ = ⟪u ρ(y|_T), hS⟫ = ⟨y|_T, eV⁻¹ (act u⁻¹ hS)⟩` for every `y`, and
  `act u⁻¹ hS` lies in `𝔞_J` (`IsSimpleRootRealization.inv_apply_mem_orthogonal`). So the
  transpose condition says that `h` and `act u⁻¹ hS`, two points of `𝔞_J`, have the same
  pairings with all restrictions `y|_T`.
  - Forward implication: hypothesis `hinj` says that points of `𝔞_J` are determined by their
    pairings with the restrictions `y|_T`. It identifies `h` with `act u⁻¹ hS`.
  - Reverse implication: substituting `h = act u⁻¹ hS`, the transpose condition is the pairing
    identity above.
- `coe_restrictedRoot_standardChamberSpace`: the restriction `α_S ∈ 𝔞_S` of a vector
  (`restrictedRoot`) is its orthogonal projection to `(span ℝ (r '' S))ᗮ`.
- `isSimpleRootTranspose_iff`:
  `IsSimpleRootTranspose i ν eV J S σ α v ↔ v ∈ 𝔞_J ∧ v = act u⁻¹ ((r α)_S)`. It follows from
  the two previous items.
- `isStandardChamberPoint_iff` (**the chamber of `(S, σ)`**). Let `B` be the simple roots of
  the chamber of `h₀`, and assume `B = r '' Δ` (hypothesis `hB`). Then
  `IsStandardChamberPoint i ν eV Δ J S σ h` holds iff `h = act u⁻¹ x` for a face point `x` of
  type `r '' S` (`IsSimpleFacePoint R h₀ (r '' S) x`). The condition `α(eV⁻¹ hS) > 0` for
  `α ∈ Δ ∖ S` says that `⟪b, hS⟫ > 0` for `b ∈ B ∖ r '' S`. Membership `hS ∈ 𝔞_S` says that
  `hS` is orthogonal to `r '' S`. So the chamber `σ⁻¹(𝔞_S^+)` is `act u⁻¹` applied to the open
  face of type `r '' S`.

## The final theorem

`standardChamberParametrization` takes the data of the statement: `G`, `T`, `i`, `ν`, `D`,
`π`, `eV`, `hW`, `R`, `hR`. It sets `act = weylIsometry i eV hW` and
`h₀ = genericPoint ν eV = eV (1 ⊗ ν)`, and collects the following facts from
`Langlands.Global.StandardChamberEuclideanModel`:

- `weylIsometry_apply`, which is the hypothesis `hact`;
- `isRootSet_of_eq`: `R` is a root set;
- `inner_genericPoint_ne_zero`: no root vanishes at `h₀`;
- `coe_positiveSimpleRoots_genericPoint`: the simple roots `B` of the chamber of `h₀` are
  `r '' Δ`;
- `eq_of_forall_pair_restrictToTorus_eq`, which is the hypothesis `hinj` for every standard `J`;
- `pair_restrictToTorus_rootVectorIn`: the Riesz vector of `y|_T`, for `y ∈ 𝔞_J^*`, lies in
  `(span ℝ (r '' J))ᗮ`;
- `exists_weylIsometry_coxeterSystem`: the relative Weyl group is finite (`hfin`), and it has a
  Coxeter system whose simple roots `r_a` lie in `posSet R h₀`, the elements of `R` with
  positive inner product with `h₀` (`hrt`), whose simple reflections act as the orthogonal
  reflections in the `r_a` (`hrefl`), whose length satisfies `ℓ(w) < ℓ(w s_a)` exactly when
  `act w (r_a) ∈ posSet R h₀` (`hlen`), and whose simple roots `r_a` exhaust `B` (`hsurj`).

From these facts, the three results of `Langlands.LinearAlgebra.GMFamilyCoxeterChambers` give
the hypotheses of `Langlands.LinearAlgebra.GMFamilyWeylChambers`:

- `hKF` (`apply_eq_of_mem_chamberClosure`, from `hrt`, `hrefl`, `hlen`): a Weyl element that
  maps a point of the closed chamber `C̄` into `C̄` fixes it;
- `hdom` (`exists_apply_mem_chamberClosure`, from `hfin`, `hrt`, `hrefl` and `hsurj`): every
  point has a translate in `C̄`;
- `hD` (`inner_apply_le_of_mem_chamberClosure`, from `hrt`, `hrefl`, `hlen`):
  `⟪w H, z⟫ ≤ ⟪H, z⟫` for `H, z ∈ C̄`.

The action preserves `R` by `act_mem_of_mem_rootVectors`.

The first step of every clause is the same, and is called `key` in the proof. An element
`σ ∈ Ω(P_J, P_S)` is the parameter of a Weyl conjugation. By
`exists_relativeWeyl_of_isWeylConjugation` (module
`Langlands.Global.StandardChamberWeylRealization`), it is realized by a Weyl element `u` that
maps `J` onto `S`. Then `isSimpleRootRealization_image` makes `act u` a realization
`r(J) → r(S)`. With `isStandardChamberPoint_iff`, every chamber point of `(S, σ)` becomes
`act u⁻¹ x` with `x` a face point of type `r(S)`. The clauses then follow:

- **The Euclidean model.** `R` is a root set (`isRootSet_of_eq`). The coroot identity is
  `eV_corootVector`. `𝔞_J = (span ℝ (r '' J))ᗮ` is a Levi space by
  `isLeviSpace_orthogonal_span`.
- **1. Weyl realization.** This is `key`.
- **2. Chambers.**
  - Regularity is `isRegular_inv_apply`, and equal positive roots is `posSet_inv_apply_eq`.
  - Nonemptiness: `exists_isSimpleFacePoint` gives a face point `x` of type `r(S)`, and
    `act u⁻¹ x` lies in the chamber.
  - Every regular point lies in a chamber. For a regular `h ∈ 𝔞_J`,
    `exists_realization_of_isRegular` gives `w` and `S' ⊆ B` such that `act w` realizes
    `r(J) → S'` and `act w h` is a face point of type `S'`. Set
    `S = {α ∈ Δ_0 : r α ∈ S'}`, so that `r '' S = S'`. Then
    `forall_mem_of_isSimpleRootRealization` and `exists_isWeylConjugation_of_relativeWeyl`
    give a Weyl conjugation whose parameter `σ` is realized by `w`, and `h = act w⁻¹ (act w h)`
    lies in the chamber of `(S, σ)`.
  - Uniqueness of `S`: `realization_unique` gives `r '' S = r '' S'`, and `r` is injective.
  - Uniqueness of `σ`: `realization_unique` gives `act u⁻¹ = act u'⁻¹` on `𝔞_S`. Restriction
    to `T` is injective (the first part of the Library's `parabolicSpacesComparison`), and so
    is the Riesz map. It therefore suffices to compare `act u ρ(y|_T)` with `act u' ρ(y|_T)`.
    Both lie in `𝔞_S`, by `pair_restrictToTorus_rootVectorIn` and
    `IsSimpleRootRealization.apply_mem_orthogonal`. Applying the equality of `act u⁻¹` and
    `act u'⁻¹` on `𝔞_S` to `act u ρ(y|_T)` gives `ρ(y|_T) = act u'⁻¹ (act u ρ(y|_T))`, and
    then `act u ρ(y|_T) = act u' ρ(y|_T)`.
- **3. Simple roots.** `mem_simpleRoots_iff` describes the simple roots of the chamber
  `act u⁻¹ x` as the vectors `act u⁻¹ (b_S)`, `b ∈ B ∖ r(S)`. Writing `b = r α` with `α ∈ Δ_0`
  and using `isSimpleRootTranspose_iff` turns this into the vectors `σ⁻¹(α_S)`,
  `α ∈ Δ_0 ∖ S`. Distinct `α` give distinct vectors: equal vectors give `(r α)_S = (r β)_S`
  (`act u⁻¹` is injective), so `r α = r β` by `eq_of_starProjection_eq`, and then `α = β`.
- **4. Walls.** Let the chambers of `(S, σ)` and `(S₂, σ₂)`, realized by `u` and `u₂`, be
  adjacent along `v = σ⁻¹(α_S) = act u⁻¹ ((r α)_S)`.
  - `apply_inv_apply_eq_of_isAdjacentAlong` shows that `act u₂ ∘ act u⁻¹` fixes
    `(span ℝ (insert (r α) (r '' S)))ᗮ` pointwise.
  - Let `y` satisfy `⟨σ(y)|_T, α^∨⟩ = 0`. Since `eV⁻¹ (r α)` is a nonzero multiple of `α^∨`
    (`eV_corootVector`), `act u ρ(y|_T) = ρ(σ(y)|_T)` is orthogonal to `r α`. It is orthogonal
    to `r '' S` because it lies in `𝔞_S`.
  - So it is fixed, `act u₂ ρ(y|_T) = act u ρ(y|_T)`. By equivariance and injectivity of the
    Riesz map, `σ₂(y)|_T = σ(y)|_T`.
- **5. The orthogonal set of `T`.** For `H` in the closed positive chamber of `𝔞_0`, the
  vector `eV H` lies in `C̄` (the simple roots are `r '' Δ`). The points are the unshifted
  `Y_Q = act u⁻¹ ((eV H)_S)`, the projection of `eV H` itself to `𝔞_S` transported to `𝔞_J`, as
  the statement requires. No affine shift by `T_0` occurs.
  - `exists_positiveOrthogonalSet` gives a positive orthogonal set `Y` with `‖Y Q‖ ≤ ‖eV H‖`
    and `Y(posSet R (act u⁻¹ x)) = act u⁻¹ ((eV H)_S)` for every realization.
  - The transpose identity `⟨y|_T, eV⁻¹ Y_Q⟩ = ⟨σ(y)|_T, H⟩` follows from equivariance. The
    projection `(eV H)_S` may be replaced by `eV H` because `ρ(σ(y)|_T)` lies in `𝔞_S`
    (`inner_starProjection_left_eq_right`).
  - The inequality `α(H) ≤ ⟪σ⁻¹(α_S), Y_Q⟫` for `α ∈ Δ_0 ∖ S` is
    `inner_le_inner_inv_apply_starProjection`, read through `isSimpleRootTranspose_iff` and
    `inner_rootVectorIn`. This is a pointwise comparison of orthogonal projections, with
    `b = r α`. The vector `eV H - (eV H)_S` lies in `span (r '' S)` and is nonnegative on
    `r '' S` (as `eV H ∈ C̄` and `(eV H)_S ⊥ r '' S`). So its coordinates in these pairwise
    obtuse simple roots are nonnegative, and `b` has nonpositive inner product with each of them
    (`inner_nonpos_of_mem_span`; Bourbaki, Ch. V, §3, no. 5, Lemma 6 (i)).
  - This inequality is the unshifted estimate underlying Lapid's (15). Lapid states (15) for
    Arthur's affine points `Y_Q(T)`, the projection of `t⁻¹(T − T_0) + T_0` (Arthur 1982,
    p. 1295), as a lower bound `c‖T‖` uniform on a cone `C` as in his Theorem 1 (Lapid 2011,
    §7, p. 326). That uniform bound is not proved here.
