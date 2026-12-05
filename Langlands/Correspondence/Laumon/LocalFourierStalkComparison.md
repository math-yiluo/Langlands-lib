# The degree-one local Fourier stalk as a global stalk

The module `Langlands.Correspondence.Laumon.LocalFourierStalkComparison` shows that an invertible
comparison `Θ : L(g)^* C₂ ≅ C₁⟦n⟧` of complexes on strict special fibres, equivariant for action
maps, identifies the stalk cohomology of `C₂` in degree `a` at a point `x₂` with the stalk
cohomology of `C₁` in degree `n + a` at a point `x₁` over `x₂`, intertwining the stalk actions
`pointStalkAction`. Applied to the chart comparison of Laumon (1987), Lemme (2.4.2.1), printed
p. 162 (`IsLocalFourierChartEquivariant`, module
`Langlands.Correspondence.Laumon.LocalFourierComparison`), with `n = 2`, it identifies the degree
`−1` stalk of the global vanishing cycles of a phase at the image of the closed pair with the
degree-one stalk of the local vanishing cycles, compatibly with the arithmetic actions. This is
the passage from global degree `−1` to local degree one in Laumon's proof of Proposition
(2.4.2.2), printed p. 163. The module supports `LocalFourierConcentrationReductionProof`.

## Declarations

All declarations are in the namespace `Langlands.Henniart.Laumon`.

Intertwining lemmas in a category:

- `transport_comp_intertwine`: composites of maps intertwining transports `T : LT X ⟶ X`
  intertwine them.
- `homology_shift_intertwine`: if `Ψ : X ⟶ Y⟦n⟧` intertwines `E₂` with the shift of `E₁`, then
  `H(Ψ) ≫ ι` intertwines `H(E₂)` and `H'(E₁)` for an isomorphism `ι : shift ⋙ H ≅ H'`.
- `comp_intertwine`: composites of maps intertwining endomorphisms intertwine them.

The comparison of stalks, for a map `g` of strict special fibres of charts `f₁`, `f₂`, complexes
`C₁`, `C₂`, `Θ : L(g)^* C₂ ⟶ C₁⟦n⟧` and points with `x₁ ≫ g = x₂`:

- `stalkComparisonMap`: `Lx₂^* C₂ ≅ Lx₁^* L(g)^* C₂ ⟶ Lx₁^*(C₁⟦n⟧) ≅ (Lx₁^* C₁)⟦n⟧`, invertible
  when `Θ` is.
- `stalkComplexComparison`: the induced map of stalk coefficient complexes followed by
  `pointSectionsShiftIso` (module `Langlands.Correspondence.Laumon.PointStalkActionTransport`),
  invertible when `Θ` is.
- `stalkComparisonIso Λ g C₁ C₂ n Θ x₁ x₂ hx a b hab` (for invertible `Θ` and `n + a = b`): the
  isomorphism of the degree `a` cohomology of `pointStalkComplex Λ f₂ C₂ x₂` with the degree `b`
  cohomology of `pointStalkComplex Λ f₁ C₁ x₁`, through the shift isomorphism of the cohomology
  functors.
- `stalkComparisonIso_comm`: if `Θ` intertwines the action maps `act₁ σ`, `act₂ σ` along a square
  `g ≫ s_σ = s_σ ≫ g`, and both points are carried to themselves by `s_σ` up to the same `τ`, then
  `stalkComparisonIso` intertwines `pointStalkAction` of `act₂` at `x₂` and of `act₁` at `x₁`.

The local Fourier case, for `ψ`, a phase `φ`, a complex `K` on `𝔸¹_k`, a complex `B` on the local
chart and an invertible `Θ : L(g)^* Φ_glob ⟶ Φ(B)⟦2⟧`, where `g = localFourierGlobalSpecialMap` and
`Φ_glob = localFourierGlobalVanishingCycles ℓ ψ φ K`:

- `localFourierStalkComparisonIso ℓ ψ φ K B Θ`: `stalkComparisonIso` with `n = 2`, `a = −1`,
  `b = 1`, at the closed pair `localFourierStrictPoint k` and its image
  `localFourierGlobalStrictPoint k φ`.
- `localFourierStalkComparisonIso_comm ℓ ψ φ S T K B Θ heq σ`: if `Θ` satisfies
  `IsLocalFourierChartEquivariant ℓ ψ φ S T K B Θ`, the isomorphism intertwines the action
  `localFourierGlobalStalkAction` of `S` on the degree `−1` global stalk with the action
  `rationalPointStalkAction` of `T` on the degree-one local stalk.

## Proofs

**`stalkComparisonIso_comm`.** The stalk actions are `semilinearStalkEndo` of the semilinear
transports. The chain of intertwinings is:

1. `stalkComparisonMap` intertwines the transport of `C₂` at `x₂` with the transport of `C₁⟦n⟧`
   for the shifted action maps (`pointStalkSemilinearTransport_comparison_shift`);
2. the latter is the conjugate of the shift of the transport of `C₁`
   (`pointStalkSemilinearTransport_shiftedActionMaps`); together (`transport_comp_intertwine`),
   `stalkComparisonMap` intertwines the transport of `C₂` with the shifted transport of `C₁`;
3. `semilinearStalkEndo_naturality` turns this into an intertwining of stalk endomorphisms, and
   `semilinearStalkEndo_shift` with `pointSectionsShiftIso` identifies the endomorphism for the
   shifted transport with the shift of the endomorphism of `C₁` (`comp_intertwine`);
4. `homology_shift_intertwine` passes to cohomology through the shift isomorphism
   `(homologyFunctor 0).shiftIso n a b`.

**The local Fourier case.** `IsLocalFourierChartEquivariant` provides, for each `σ`, a square
`sq` and the equivariance of `Θ` along it in the form required by `stalkComparisonIso_comm`.
The points are carried to themselves by `s_σ` up to `strictResidueGalois σ`
(`rationalStrictChartPoint_galois`). The hypothesis of `IsLocalFourierChartEquivariant` and the
conclusion of `localFourierStalkComparisonIso_comm` are stated with the Library's forms of the
objects. The terms produced by `stalkComparisonIso_comm` are definitionally equal to them, but the
kernel's check of this equality through the derived functors is very expensive. Both conversions
are therefore made with the tactic `congr_memo` (module `Langlands.Tactic.CongrMemo`), after
unfolding `rationalPointStalkAction` to `pointStalkAction`.
