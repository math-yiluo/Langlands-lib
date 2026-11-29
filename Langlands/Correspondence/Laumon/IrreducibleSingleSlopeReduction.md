# An irreducible representation has a single slope, from slope exactness

Lean module: `Langlands.Correspondence.Laumon.IrreducibleSingleSlopeReduction`
(namespaces `Representation.IsIrreducible` and `Langlands.Henniart.Laumon`).

## Statement

`IrreducibleSingleSlopeReductionStatement.{u₁, u₂, u₃, u₄}` is the implication

`SlopesExactStatement.{u₁, u₂, u₃, u₄} → IrreducibleSingleSlopeStatement.{u₁, u₂, u₃, u₄}`

between two statements of the Library, in the same universes:

- `SlopesExactStatement` (module `Langlands.Correspondence.Laumon.Slopes`) says, among other
  clauses, that for a continuous ℓ-adic representation `A` with a finite model (with `ℓ`
  invertible in the residue field of `K` and `f : H →* (Ω ≃ₐ[K] Ω)` a topological embedding
  whose image contains wild inertia), the slope summands `V_μ = slopeSummand f A μ` form an
  internal direct sum of the space of `A` and each `V_μ` is stable under `H`.
- `IrreducibleSingleSlopeStatement` (module `Langlands.Correspondence.Laumon.SlopeCalculus`)
  says that, in the same setting, if `A` is irreducible of rank `r`, its set of slopes is
  `{s(V)/r}`, where `s(V) = ladicSwan f A`, and `V_{s(V)/r}` is the whole space.

The module proves the implication: `irreducibleSingleSlope_of_slopesExact :
IrreducibleSingleSlopeReductionStatement.{u₁, u₂, u₃, u₄}`. With a proof of
`SlopesExactStatement` in the same universes it gives `IrreducibleSingleSlopeStatement`.

This is the argument of Laumon (2.1.2.4)–(2.1.2.5): the slope decomposition is stable, so an
irreducible module is purely of one slope `λ`, and then `s(V) = λ · r`.

## General lemmas on irreducible representations

For a representation `ρ` of a monoid `G` on a vector space `V` over a field `k` with
`Representation.IsIrreducible ρ`:

- `Representation.IsIrreducible.submodule_bot_ne_top`: `V ≠ 0`, that is, `⊥ ≠ ⊤` in
  `Submodule k V`;
- `Representation.IsIrreducible.submodule_eq_bot_or_eq_top`: a `G`-stable subspace is `⊥` or
  `⊤` (it defines a subrepresentation, and the lattice of subrepresentations is simple);
- `Representation.IsIrreducible.exists_eq_top_of_isInternal`: if `V` is the internal direct
  sum of a family `N : ι → Submodule k V` of `G`-stable subspaces, there is an `i` with
  `N i = ⊤` and `N j = ⊥` for all `j ≠ i`.

## Proof (as implemented)

`exists_eq_top_of_isInternal`: each `N i` is `⊥` or `⊤`. If none were `⊤`, all would be `⊥`
and their supremum, which is `⊤` by internality, would be `⊥`, contradicting
`submodule_bot_ne_top`. If `N i = ⊤`, then for `j ≠ i` the subspace `N j` is disjoint from
`N i = ⊤` (independence of an internal sum), so `N j = ⊥`.

`irreducibleSingleSlope_of_slopesExact`: from `SlopesExactStatement` take the internal sum and
stability clauses for `A` and apply `exists_eq_top_of_isInternal` to the family
`slopeSummand f A`. This gives `μ₀` with `V_{μ₀} = ⊤` and `V_μ = ⊥` for `μ ≠ μ₀`. The rank
`r` is the dimension of `⊤`, nonzero as `⊤ ≠ ⊥`. In the finite sum
`s(V) = ∑ᶠ μ, μ · dim V_μ` only `μ₀` contributes (`finsum_eq_single`), so `s(V) = μ₀ · r` and
`s(V)/r = μ₀`. The slope set `slopeSupport f A`, the set of `μ` with `V_μ ≠ ⊥`, is therefore
`{μ₀}`, and `V_{μ₀} = ⊤`.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), (2.1.2.4)–(2.1.2.5), p. 152.

## Dependencies

The module imports `Langlands.Correspondence.Laumon.SlopeCalculus`. It uses no declaration of
weil-conjectures. Its declarations depend only on `propext`, `Classical.choice` and
`Quot.sound`.
