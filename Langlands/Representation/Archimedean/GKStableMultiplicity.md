# Chain conditions from compact multiplicities

Lean module: `Langlands.Representation.Archimedean.GKStableMultiplicity`
(namespace `Langlands.Archimedean.GKStableSubspaces`).

## Setting

`K` is a group and `L` a complex Lie algebra. Both act on a complex vector space `V`, by
`ρ : Representation ℂ K V` and `π : L →ₗ⁅ℂ⁆ Module.End ℂ V`. The stable subspaces form the
lattice `GKStableSubspaces ρ π` of the module `Langlands.Representation.Archimedean.GKCompositionSeries`.
Its elements are the subspaces `W` with `IsGKSubmodule ρ π W`. A matrix representation
`τ : K →* Matrix (Fin d) (Fin d) ℂ` has the space `gkIntertwiners ρ d τ` of `K`-intertwiners
`T : (Fin d → ℂ) →ₗ[ℂ] V`, that is, maps with `T (τ k *ᵥ x) = ρ k (T x)`.

## Contents

* `multiplicitySpace ρ W d τ : Submodule ℂ (gkIntertwiners ρ d τ)` is the subspace of the
  intertwiners all of whose values lie in a subspace `W` of `V`. If `W` is `K`-stable, it is
  identified with `Hom_K(τ, W)`. The definition, and the dimension argument below, apply to
  arbitrary finite-dimensional `τ`, irreducible or not. Only when `τ` is irreducible and `W`
  is a semisimple `K`-representation is its dimension the usual multiplicity of `τ` in `W`. For
  reducible `τ` the dimension is not a count of copies of `τ`. For example, take `K = U(1)` and
  `τ = 1 ⊕ χ` with `χ` a nontrivial character. Then `Hom_K(τ, W)` is two-dimensional both for
  `W = 1 ⊕ 1`, which contains no copy of `τ`, and for `W = 1 ⊕ χ`, which contains one.
* `mem_multiplicitySpace` unfolds membership.
* `multiplicitySpace_mono` says the space grows with `W`.
* `wellFounded_of_exists_intertwiner`. Let `ι` be a finite type and `τ i` (`i : ι`) matrix
  representations of `K`. Assume:
  * `hfd`: each `gkIntertwiners ρ (d i) (τ i)` is finite-dimensional;
  * `hstep`: for every strict inclusion `W < N` of stable subspaces there are an `i` and an
    intertwiner `T` from `τ i` into `ρ` that takes all its values in `N` and some value
    outside `W`.

  Then `GKStableSubspaces ρ π` satisfies `WellFoundedLT` (descending chain condition) and
  `WellFoundedGT` (ascending chain condition).

## Proof

Let `m W` be the sum over `i` of the dimensions of `multiplicitySpace ρ W (d i) (τ i)`. These
dimensions are finite by `hfd`. By monotonicity, `W ≤ N` implies that each summand for `W` is
at most the one for `N`. If `W < N`, the intertwiner `T` from `hstep` lies in the space for `N`
but not in the space for `W`. So that summand strictly increases, and hence `m` is strictly
monotone into `ℕ`. Then `WellFoundedLT` follows from `StrictMono.wellFoundedLT`. The values of
`m` are bounded by `m ⊤`, so `m` is a strictly monotone map into `Fin (m ⊤ + 1)`. Since that
type is finite, `StrictMono.wellFoundedGT` gives `WellFoundedGT`.

## Use

The module `Langlands.Representation.Archimedean.ComplexStandardFiniteLengthProof` applies
`wellFounded_of_exists_intertwiner` to complex standard modules. There the `τ i` are finitely
many finite-dimensional `U(n)`-representations on orbit spans, which need not be irreducible.
The bound is a sum of dimensions of spaces of `U(n)`-intertwiners, and it detects every strict
inclusion.
