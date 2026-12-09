# Covariant partial values are determined by an equivariant form

Let `ρ` be a smooth representation of a topological group `G` on a complex vector space
`V`, `N` a subgroup of `G` and `χ` a character of `N` with open kernel. The module
`Jacquet/CharacterAveraging` defines the twisted average `characterAverage` over a compact
open subgroup `K` of `N`: the mean over the finite `K`-orbit of `v` for the twisted action
`n ↦ χ(n)⁻¹ ρ(n)`.

This module considers a relation `H v z`, read as "`v` has value `z`". It is closed under
sums and scalar multiples (`H v z → H w z' → H (v + w) (z + z')`,
`H v z → H (c • v) (c * z)`) and `χ`-covariant under `N`
(`H v z → H (ρ n v) (χ n * z)`).

## Results

- `characterAverage_value`: every twisted compact average of `v` has the same value as
  `v`. The average is a finite convex combination of covariant translates of `v`.
- `eq_of_characterAverage_value`: assume the relation is single-valued, and that `N` is
  exhausted by a monotone sequence of compact open subgroups. Let `V'` be an `N`-stable
  subspace such that `V'` and the character relations `ρ(n) w - χ(n) w` span `V`. Let `J`
  be a `χ`-equivariant linear form (an element of `functionals N χ ρ`) such that every
  `v ∈ V'` has value `J v`. Then every value of the relation is the value of `J`:
  `H v z → z = J v`.

## Use

The modules on Jacquet integrals use `eq_of_characterAverage_value` with `H v z` the
assertion that the Jacquet integral of `v` stabilizes to `z`. It shows that a stabilized
Jacquet integral coincides with an equivariant form known on a spanning subspace, such as
the space of sections supported in the open cell.

## Origin

The argument is the averaging argument of Jacquet functionals: averaging over compact
open subgroups of `N` kills the character relations, and the exhaustion
`eventually_characterAverage_mem` (module `Jacquet/CharacterAveraging`) moves every
vector into `V'` after averaging.
