# A maximal compact subgroup of `GG(ℝ)` containing the compact part of `K_∞`

Lean module: `Langlands.Shimura.PEL.HarrisRealMaximalCompact`.

Let `D : CentralSimpleUnitaryData E F A n` be central simple unitary data with Harris signature
charts `C`, `σ = D.rationalInvolution`, `G = GG(ℝ) = σ.Points ℝ`, `ν = multiplier σ` the real
multiplier, `G₁ = normOne σ` the slice `|ν| = 1` (the elements with `ν² = 1`), and
`K_∞ = D.archimedeanCentralizer C` Kottwitz's centralizer of the Hodge point. The module
`Langlands.Shimura.PEL.HarrisNormOneMaximalCompact` gives a maximal compact subgroup of `G₁`
containing `K_c = harrisNormOneCompact D C = K_∞ ∩ G₁`, and shows that a compact overgroup of
`K_c` in `G₁` on which `ν = 1` equals `K_c`. This module transports that subgroup to `G` and
compares it with `K_∞`. No rank condition on the signature is assumed: when every multiplier of
`G` is positive the subgroup below is `K_∞ ∩ ker ν` itself, and otherwise (for example for
`GU(1,1)` over `ℚ`) it may contain `K_∞ ∩ ker ν` with index two.

## Results (namespace `Langlands.Shimura.KottwitzReal`)

* `le_normOne_of_isCompact`: every compact subgroup `L` of `G` lies in `G₁`. The image of `L`
  under the continuous map `g ↦ ν(g) ∈ ℝ` is bounded, so `|ν(g)|^k` and `|ν(g⁻¹)|^k` are bounded
  in `k` for `g ∈ L`; hence `|ν(g)| = 1` and `ν(g)² = 1`.
* `harrisNormOneMaximalCompact D C : Subgroup G₁`: a maximal compact subgroup of `G₁` containing
  `K_c`, chosen from `exists_harrisNormOneMaximalCompact`; `harrisNormOneMaximalCompact_spec`
  records these two properties.
* `harrisRealMaximalCompact D C : Subgroup G`: its image under the inclusion `G₁ → G`, with
  `harrisRealMaximalCompact_le_normOne`, `isCompact_harrisRealMaximalCompact`, and
  `harrisRealMaximalCompact_isMaximalCompact`: it is a maximal compact subgroup of `G`
  (`CompactIwasawa.IsMaximalCompact`). A compact overgroup `L` lies in `G₁` by
  `le_normOne_of_isCompact`, its preimage in `G₁` is a compact overgroup of the maximal compact
  subgroup of `G₁`, hence equal to it.
* `archimedeanCentralizer_inf_ker_le_harrisRealMaximalCompact`:
  `K_∞ ⊓ ker ν ≤ harrisRealMaximalCompact D C`.
* `mem_archimedeanCentralizer_inf_ker_of_mem`: an element of `harrisRealMaximalCompact D C`
  with positive multiplier lies in `K_∞ ⊓ ker ν`. Its multiplier is `1` (it squares to `1` and is
  positive), and the elements of the maximal compact subgroup of `G₁` with multiplier `1` form a
  compact overgroup of `K_c` with trivial multiplier, hence equal `K_c`
  (`harrisNormOneCompact_eq_of_le_ker`).
* `mem_subgroupOf_harrisRealMaximalCompact_iff`: for `x` in `harrisRealMaximalCompact D C`,
  `x ∈ (K_∞ ⊓ ker ν).subgroupOf (harrisRealMaximalCompact D C)` if and only if `0 < ν(x)`.
* `isOpen_subgroupOf_harrisRealMaximalCompact`: this subgroup is open in
  `harrisRealMaximalCompact D C`, being the preimage of `(0, ∞)` under the continuous multiplier.
* `exists_harrisRealMaximalCompact_cosetRepresentatives`: there are `m` and
  `r : Fin m → harrisRealMaximalCompact D C` with `∀ x, ∃! j, x * (r j)⁻¹` in that subgroup:
  `r = ![1, g₀]` when some `g₀` has negative multiplier, `r = ![1]` otherwise.
* `isAdmissible_archimedeanCentralizer_of_harrisRealMaximalCompact`: a representation
  `π : G →* (V →L[ℂ] V)` on a complex normed space that is admissible relative to
  `harrisRealMaximalCompact D C` (`Langlands.Archimedean.IsAdmissible`) is admissible relative to
  `K_∞`. By `Langlands.Archimedean.IsAdmissible.of_finiteIndex`
  (module `Langlands.Automorphic.PlaceComponentFiniteIndexAdmissibility`) it is admissible
  relative to the open subgroup `K_∞ ⊓ ker ν` of finite index, and by
  `Langlands.Archimedean.IsAdmissible.mono` relative to the larger group `K_∞`.

## Source

The facts used are standard: a compact subgroup of `ℝˣ` lies in `{±1}`, and a subgroup of
index at most two cut out by a continuous character with values in `{±1}` is open. The
comparison of `K_c` with maximal compact subgroups follows the module
`Langlands.Shimura.PEL.HarrisNormOneMaximalCompact`.
