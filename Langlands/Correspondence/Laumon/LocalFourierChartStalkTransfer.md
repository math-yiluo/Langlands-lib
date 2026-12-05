# Equivariant stalks from a comparison of vanishing cycles

## Setting

`Λ` is a commutative condensed ring object, `k` a field, and `A` a ring with a
map `ι` to the strict henselization of the end ring of `k`. For schemes
`f₁ : X₁ ⟶ Spec A` and `f₂ : X₂ ⟶ Spec A` let
`m : strictChartSpecial ι f₁ ⟶ strictChartSpecial ι f₂` be a map of strict
special fibres. Let `G` be a complex on the strict special fibre of `f₂`, `B` a
complex on that of `f₁`, and `Θ : Lm^* G ⟶ B[2]` an isomorphism. Let `x` and
`y` be points of the two strict special fibres with values in a ring `F` and
`x ≫ m = y`.

The point stalk cohomology `pointStalkCohomology` and its action
`pointStalkAction` come from `NearbyCycleContinuity`. The three isomorphisms
`pointStalkCohomologyPullbackIso`, `pointStalkCohomologyMapIso` and
`pointStalkCohomologyShiftIso` come from `PointStalkPullbackShift`, and the
statements that they intertwine the actions come from
`PointStalkActionTransfer`.

## Contents

Generic statements:

- The definition `chartComparisonStalkIso` is the isomorphism from the stalk
  cohomology of `G` at `y` in degree `-1` to the stalk cohomology of `B` at
  `x` in degree `1`. It composes three isomorphisms. The inverse of
  `pointStalkCohomologyPullbackIso` identifies the stalk of `G` at `y` with the
  stalk of `Lm^* G` at `x`. Then `pointStalkCohomologyMapIso` of `Θ` leads to
  the stalk of `B[2]` at `x` in degree `-1`. Finally
  `pointStalkCohomologyShiftIso` gives the stalk of `B` at `x` in degree `1`.
- `chartComparisonStalkIso_hom_comm`: suppose `G` and `B` carry maps
  `actG σ hσ : L(s_σ)^* G ⟶ G` and `actB σ hσ : L(s_σ)^* B ⟶ B` for the
  Galois automorphisms `s_σ` of the strict special fibres. Suppose
  `sq : m ≫ s_σ = s_σ ≫ m` is a commutative square. Suppose finally that `Θ`
  carries the map on `Lm^* G` obtained from `actG σ hσ` through
  `pullbackSquareComparison Λ sq` to the shift by `[2]` of `actB σ hσ`. Then, for every ring endomorphism `τ` of
  `F` compatible with `x` and `y`, `chartComparisonStalkIso` intertwines the
  actions of `σ` on the two stalk cohomologies. The hypothesis on `Θ` is
  stated in the same form as in `IsLocalFourierChartEquivariant`.

The local Fourier charts (notation of `LocalFourierComparison`):

- The definition `localFourierChartStalkIso` specializes
  `chartComparisonStalkIso` to the map of strict special fibres induced by
  `localFourierGlobalChartMap k φ`. Here `G` is the global vanishing cycles
  `localFourierGlobalVanishingCycles ℓ ψ φ K`: the vanishing cycles, on the
  global chart, of the shifted extended Fourier kernel of an input `K`
  (not of its Fourier transform). `B` is the
  local vanishing cycles of the unshifted local Fourier kernel of a lisse `V`.
  The points are `localFourierStrictPoint k` and
  `localFourierGlobalStrictPoint k φ`. For an invertible `Θ` the result is an
  isomorphism from the degree `-1` stalk of the global vanishing cycles at
  `localFourierGlobalStrictPoint k φ` to the local Fourier stalk
  `localFourierStalk ℓ ψ φ (localFourierInput ℓ V)`.
- `localFourierChartStalkIso_hom_comm`: let `S` be maps on the global
  vanishing cycles and `T` a local Fourier system. If `Θ` satisfies
  `IsLocalFourierChartEquivariant ℓ ψ φ S T K _ Θ`, then
  `localFourierChartStalkIso` intertwines the action
  `localFourierGlobalStalkAction ℓ ψ φ S K σ` (in degree `-1`) with
  `localFourierStalkAction ℓ ψ φ T (localFourierInput ℓ V) σ`, for every `σ`.

## Proofs

`chartComparisonStalkIso_hom_comm` combines the three equivariance statements
of `PointStalkActionTransfer`. The first is
`pointStalkCohomologyPullbackIso_hom_comm` for the maps on `Lm^* G` obtained
through `sq`. The second is `pointStalkCohomologyMapIso_hom_comm` for `Θ`; its
hypothesis is the hypothesis on `Θ`. The third is
`pointStalkCohomologyShiftIso_hom_comm` for the shifted maps on `B[2]`.

`localFourierChartStalkIso_hom_comm` takes, for each `σ`, the square `sq` and
the equation provided by `IsLocalFourierChartEquivariant`, and applies
`chartComparisonStalkIso_hom_comm`. The family of pulled-back maps is
`pulledBackActionMaps` of the squares of `IsLocalFourierChartEquivariant`. The
point `τ` is the Galois automorphism `strictResidueGalois σ` of the strict
residue field, for which `rationalStrictChartPoint_galois` gives the
compatibility of both points. The global and local stalk actions are defined
through `rationalPointStalkAction`, which unfolds to `pointStalkAction` at
these data.

Implementation note: the global vanishing cycles, the map of strict special
fibres and the square of `IsLocalFourierChartEquivariant` mention the global
chart through different but definitionally equal forms of its target scheme
and of the instances of its derived category. Both steps are therefore made
with the tactics `opaque_app%` and `opaque_cast` from
`Langlands.Tactic.OpaqueExpand`. These tactics treat the derived functors and
pullback comparisons as opaque constants, so the remaining comparison is
between unfolded definitions.

## Source

Laumon (1987), Lemme (2.4.2.1)(ii), printed p. 162, identifies the pullback
of the vanishing cycles of the shifted extended Fourier kernel on the global
chart with the vanishing cycles of the local Fourier kernel, shifted by `[2]`;
this is the comparison `Θ` consumed here. Définition (2.4.2.3), printed p. 163,
defines the local Fourier transforms as the corresponding stalks. The
identification of a stalk of the global kernel cycles with a stalk of the
vanishing cycles of the transformed complex on the target trait is the separate
Proposition (2.3.2.1)(iii), printed p. 160, which this module does not use. The
proof of Proposition (2.5.3.1), printed pp. 166–167, reads off the local
transforms of tame characters from global stalks through both identifications. This module provides the step from an equivariant
comparison of vanishing cycles to an equivariant isomorphism of stalks. It is
a formal consequence of the properties of derived pullback and shifts, and the
statements are derived from Laumon's argument rather than stated in the
source.
