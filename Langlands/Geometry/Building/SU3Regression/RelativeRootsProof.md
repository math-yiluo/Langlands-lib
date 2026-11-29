# The quasi-split `SU_3`: proof of `SU3RelativeRootsStatement`

Module `Langlands.Geometry.Building.SU3Regression.RelativeRootsProof`.

The theorem `Langlands.Geometry.Building.su3RelativeRoots` proves exactly
`Langlands.Geometry.Building.SU3RelativeRootsStatement.{u}` of
`Langlands.Geometry.Building.SU3Regression.RootsAndBuilding`, at an arbitrary universe `u`.
The statement's Markdown (`RootsAndBuilding.md`) records the conventions and the source,
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §2.7 (printed pp. 108–109).

Fix `F`, `E`, `H`, `w`, `hw`, write `G = HermitianRoot.SchemeModel.groupScheme F E H w hw`, and
let `D : KPBuildingDatum G`, with maximal split torus `D.base.i : S → G`. The proof uses only
that `D.base.i` is a maximal split torus (`D.base.isMaximalSplitTorus`) and that `G` is
connected reductive (`D.base.isConnectedReductive`). It does not use the hypothesis
`D.SatisfiesGroupAxioms`, and it works for every datum, not only for a constructed one.

## The diagonal torus

The facts about the diagonal cocharacter `λ = HermitianRoot.SchemeModel.cocharacter F E H w hw`,
`t ↦ diag(t, 1, t⁻¹)`, are proved in
`Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots`:

- `HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter`: `λ` is a maximal split torus
  (via `splitRank_le_one`, the bound `splitRank G ≤ 1` from the Witt index of the
  three-dimensional Hermitian form);
- `HermitianRoot.SchemeModel.relativeRoots_cocharacter`: `relativeRoots λ = {a₀, -a₀, 2 • a₀,
  -(2 • a₀)}` for the identity character `a₀ = 𝟙 𝔾ₘ` (computed after extension of scalars to
  `E`, where `G` becomes `SL₃`);
- `HermitianRoot.SchemeModel.not_isSplitTorus_of_isMaximalTorus`: no maximal torus of `G` is
  split.

## Transport to the datum

The Library's `maximalSplitTorusConjugacy` (all maximal split tori of a connected reductive
group are conjugate) gives `g ∈ G(F)` and an isomorphism `e : S ≅ 𝔾ₘ` of group schemes with
`D.base.i ≫ Int(g) = e ≫ λ`. Repackaged as an isomorphism `σ : S ≅ 𝔾ₘ` of commutative group
schemes, the Library's `relativeRoots_image_of_transport` gives
`characterLattice.congr σ '' Φ(S, G) = relativeRoots λ`. Let `c = characterLattice.congr σ`, an
additive isomorphism `X^*(S) ≅ X^*(𝔾ₘ)`, and `a = c⁻¹(a₀)`.

1. **Rank one.** `X^*(S) ≅ X^*(𝔾ₘ) = End(𝔾ₘ) ≅ ℤ` (`c` and the Library's `gmEndEquiv F`), so
   `Module.finrank ℤ (characterLattice S) = 1`.
2. **`Φ(S, G) = {a, -a, 2a, -2a}`.** `χ ∈ Φ(S, G)` iff `c χ ∈ c '' Φ(S, G) = {a₀, -a₀, 2 • a₀,
   -(2 • a₀)}`, and `c` commutes with negation and with `2 •`, so this holds iff
   `χ ∈ {a, -a, 2 • a, -(2 • a)}`. In particular `2 • a ∈ Φ(S, G)`, so `a` is multipliable.
3. **Not split.** For every maximal torus `j : T → G`, `T` is not split
   (`not_isSplitTorus_of_isMaximalTorus`).
