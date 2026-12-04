# The discrete part of a unitary representation is a Hilbert sum of irreducibles

The module `Langlands.Representation.Unitary.DiscretePartHilbertSum` (namespace
`Langlands.Analysis`) proves that the discrete part `discretePart ρ` of a norm-preserving
representation `ρ : Representation ℂ H E` of a group `H` on a complex Hilbert space `E` is the
closure of the sum of a pairwise orthogonal family of irreducible subrepresentations
(`IsIrreducibleSubrepresentation`, module `Langlands.Representation.Unitary.DiscretePart`).

This is the decomposition of the discrete spectrum into irreducible summands used, for example,
in Getz–Hahn, *An Introduction to Automorphic Representations* (2024), §9.1, (9.6), where the
discrete spectrum is defined as the closed span of the irreducible subrepresentations.

## Declarations

- `boundedAction ρ hρ : H →* (E →L[ℂ] E)`: the representation as bounded operators, for
  `hρ : ∀ h x, ‖ρ h x‖ = ‖x‖` (each `ρ h` has norm at most `1`); `boundedAction_apply`.
- `topologicalClosure_sSup_invariant`: the closure of the sum of a set of invariant subspaces is
  invariant (the sum by induction over `Submodule.iSup_induction`, the closure because each
  `ρ h` is continuous).
- `discretePart_invariant`: `discretePart ρ` is invariant.
- `starProjection_map_comm`: the orthogonal projection onto a closed invariant subspace `Q`
  commutes with every `ρ h` (its orthogonal complement is invariant, `orthogonal_invariant`).
- `exists_irreducible_le_of_starProjection_ne_zero`: if `V` is an irreducible subrepresentation,
  `Q` a closed invariant subspace, and the projection onto `Q` does not vanish at some `x ∈ V`,
  then `Q` contains an irreducible subrepresentation.
- `exists_irreducible_le_of_le_discretePart`: every nonzero closed invariant subspace of
  `discretePart ρ` contains an irreducible subrepresentation.
- `exists_orthogonal_irreducible_family_superset`: every pairwise orthogonal set `A₀` of
  irreducible subrepresentations is contained in a set `A` of irreducible subrepresentations,
  pairwise orthogonal (`Submodule.IsOrtho`), with `(sSup A).topologicalClosure = discretePart ρ`.
- `exists_orthogonal_irreducible_family`: the case `A₀ = ∅`.
- `exists_orthogonal_irreducible_family_mem`: the case `A₀ = {V}` for one irreducible
  subrepresentation `V`; then `V ∈ A`.

## Proofs

**Projection lemma.** Let `T` be the projection onto `Q` restricted to `V`, a bounded operator
`V → E` intertwining the restricted action on `V`
(`Langlands.TraceFormula.IsotypicTrace.restrictAction`) with `ρ`. Then `B = T* T` is a bounded
operator on `V` commuting with the restricted action: for `v, w ∈ V` and `a ∈ H`,
`⟨B (a v), w⟩ = ⟨T a v, T w⟩ = ⟨a T v, a T (a⁻¹ w)⟩ = ⟨B v, a⁻¹ w⟩ = ⟨a B v, w⟩`, using that `ρ`
and its restriction preserve inner products. The restricted action is topologically irreducible
(`restrictAction_irreducible`), so by Schur's lemma for unitary representations
(`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`) `B = c • id`. Taking inner products,
`‖T v‖² = c̄ ‖v‖²` for all `v ∈ V`; evaluating at `x` gives `c̄ = r²` with
`r = ‖T x‖ / ‖x‖ > 0`, hence `‖T v‖ = r ‖v‖`. The range `W` of `T` is therefore closed
(`ContinuousLinearMap.antilipschitz_of_bound`, `AntilipschitzWith.isClosed_range`), invariant,
contained in `Q` and nonzero. It is irreducible: for a closed invariant `W' ≤ W`, the subspace
`T⁻¹(W')` of `V`, viewed in `E`, is closed (`V` is closed) and invariant, hence `0` or `V`; in the
first case `W' = 0` because `T` is injective, in the second `W' = W`.

**Nonzero subspaces of the discrete part.** If a closed invariant `Q ≤ discretePart ρ` contained
no irreducible subrepresentation, the projection lemma would put every irreducible
subrepresentation in `Qᗮ`; then `discretePart ρ ≤ Qᗮ` (`Qᗮ` is closed), so `Q ≤ Qᗮ` and `Q = 0`.

**Zorn's lemma.** The sets of pairwise orthogonal irreducible subrepresentations, ordered by
inclusion, have unions of chains as upper bounds, so a maximal such set `A` containing `A₀`
exists (`zorn_subset_nonempty`). For it, let
`K = (sSup A).topologicalClosure ≤ discretePart ρ`, closed and invariant. If `K ≠ discretePart ρ`,
then `Q = Kᗮ ⊓ discretePart ρ` is a nonzero closed invariant subspace of the discrete part: for
`y ∈ discretePart ρ ∖ K`, `y − P_K y` is a nonzero element of `Q`. It contains an irreducible
`W`, orthogonal to every member of `A` (they lie in `K`) and not in `A` (otherwise `W ≤ K ∩ Kᗮ`).
Then `insert W A` contradicts maximality.
