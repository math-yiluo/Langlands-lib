# Restriction of Hilbert representations from `G` to `⁰G`

Let `R : RealReductiveGroup 𝔸 G` be a linear real reductive group of inner type
(`hR : R.IsInnerType`). Then `G = ⁰G · A_G` with `A_G = R.splitComponent` central, and every
`g ∈ G` is `m a` with `m = zeroProjection hR g ∈ ⁰G` and `a = splitProjection hR g ∈ A_G`
(module `Langlands.Representation.RealReductive.ZeroReductiveProjection`). Fix a character
`χ : A_G →* ℂˣ`. A Hilbert representation `π` of `G` has `A_G`-character `χ⁻¹` if
`π(a) x = χ(a)⁻¹ x` for all `a ∈ A_G` and `x`. This module proves clauses (a) and (b) of
`CompactCentreTraceTransferStatement` (module
`Langlands.Representation.RealReductive.CompactCentreTraceTransfer`): such representations
correspond to Hilbert representations of `⁰G` by restriction. The correspondence follows from the
product decomposition `G = ⁰G × A_G` with `A_G` central, which is part (i) of
`SplitComponentProductStatement`, proved in the Library as `splitComponentProduct`. Wallach 1988,
2.2.2, printed p. 48, is a source for that decomposition: there `S × ⁰G⁺ → G⁺` is an
isomorphism of Lie groups.

## Contents

All declarations are in the namespace `Langlands.RealReductive.RealReductiveGroup`.

- `action_eq_smul_action_zeroProjection`: for `π` with `A_G`-character `χ⁻¹`,
  `π(g) = χ(a)⁻¹ π(m)` where `g = m a`.
- `extendRepresentation hR χ hχ σ`, for `χ` with `a ↦ (χ a : ℂ)` continuous and a Hilbert
  representation `σ` of `⁰G`: the Hilbert representation `m a ↦ χ(a)⁻¹ σ(m)` of `G` on the
  space of `σ`, with `extendRepresentation_action_apply`. It has `A_G`-character `χ⁻¹`
  (`extendRepresentation_action_splitComponent`), and `σ` is equivalent to its restriction to
  `⁰G` (`isEquivalent_restrict_extendRepresentation`).
- For `π`, `π'` with `A_G`-character `χ⁻¹`:
  - `isEquivalent_iff_restrict`: `π ≃ π'` if and only if `π|⁰G ≃ π'|⁰G`;
  - `isIrreducible_iff_restrict`: `π` is irreducible if and only if `π|⁰G` is;
  - `isUnitary_iff_restrict`: on a nonzero space, `π` is unitary if and only if `π|⁰G` is
    unitary and `‖χ a‖ = 1` for every `a ∈ A_G`.
- Admissibility, for every Hilbert representation `π` of `G`:
  - `mem_maximalCompact_zeroReductive_iff` and `maximalCompactEquiv hR`: the maximal compact
    subgroup of `R.zeroReductive hR` is `K = R.maximalCompact` viewed in `⁰G`, as an
    isomorphism of topological groups;
  - `intertwiners_restrict`: the `K`-intertwiners of a matrix representation into `π` and into
    `π|⁰G` coincide, for matrix representations corresponding under `maximalCompactEquiv`;
  - `isAdmissible_iff_restrict`: `π` is admissible for `R.maximalCompact` if and only if
    `π|⁰G` is admissible for `(R.zeroReductive hR).maximalCompact`.

## Proofs

**The formula `π(g) = χ(a)⁻¹ π(m)`.** `g = m a` and `π(a)` is the scalar `χ(a)⁻¹`, which
commutes with the linear map `π(m)`.

**The extension.** `g ↦ χ(splitProjection g)⁻¹ σ(zeroProjection g)` is multiplicative because
both projections are homomorphisms and scalars commute with `σ`. Joint continuity follows from
continuity of the projections, of `χ` and of `σ`. On `a ∈ A_G` the projections give `a` and
`1`; on `m ∈ ⁰G` they give `1` and `m`, so the restriction to `⁰G` is `σ` itself and the
identity of the space is an equivalence.

**Equivalence.** An equivalence `e` of `π|⁰G` with `π'|⁰G` intertwines `π(m)` and `π'(m)`; by
the formula and linearity of `e` it intertwines `π(g) = χ(a)⁻¹ π(m)` and `π'(g)`. The converse
restricts an equivalence to `⁰G`.

**Irreducibility.** A closed subspace is `G`-invariant if and only if it is `⁰G`-invariant,
since `π(g) = χ(a)⁻¹ π(m)` and subspaces are stable under scalars.

**Unitarity.** If `π` is unitary, so is `π|⁰G`; for a nonzero `x`,
`‖x‖ = ‖π(a) x‖ = ‖χ(a)‖⁻¹ ‖x‖` gives `‖χ(a)‖ = 1`. Conversely, if `π|⁰G` is unitary and
`|χ| = 1`, then `⟨π(g) x, π(g) y⟩ = |χ(a)|⁻² ⟨π(m) x, π(m) y⟩ = ⟨x, y⟩`.

**Admissibility.** `(R.zeroReductive hR).maximalCompact = R.maximalCompact.subgroupOf R.zeroGroup`
(`zeroReductive_maximalCompact`) and `R.maximalCompact ≤ R.zeroGroup`
(`maximalCompact_le_zeroGroup`), so the two maximal compact subgroups are the same subgroup of
`G`, and `maximalCompactEquiv` is the identity on elements of `G`. Continuous matrix
representations `τ` of `K` and `τ₀` of the maximal compact subgroup of `R.zeroReductive hR`
correspond by composing with `maximalCompactEquiv` or its inverse, the corresponding
intertwiner spaces are equal, and admissibility asks that all of them be finite dimensional.
