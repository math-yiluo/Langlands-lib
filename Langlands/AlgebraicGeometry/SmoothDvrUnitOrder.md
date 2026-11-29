# Orders of units of the generic fibre along the special fibre

Helper module of the proof of `Langlands.AbelianScheme.OmegaMinimalOpenStatement`. It contains
no `sorry` and no new axioms.

## Mathematical content

Let `R` be a discrete valuation ring with uniformizer `π` and fraction field `K`, and let `Y` be
a scheme over `Spec R` with generic fibre `j : Y_K = Y ×_R K → Y`, an open immersion. Over an
affine open `N` of `Y` the ring `Γ(Y_K, j⁻¹N)` is `Γ(Y, N)[1/π]`.

For a section `c` of `Y_K` over `j⁻¹N` and a point `w` of `N`, say that `c` *has order `n` at
`w`* if on some affine open neighbourhood `N' ⊆ N` of `w` the restriction of `c` is `π^n` times
the restriction of a unit of `Γ(Y, N')`. When `Y` is smooth over `R`, every unit `c` of
`Γ(Y_K, j⁻¹N)` has an order at every point `w ∈ N` of the special fibre, and the order is unique
(flatness suffices for uniqueness). The witness for `w` is a witness at every point of `N'`, so
the order is locally constant along the special fibre, and multiplying `c` by a unit of
`Γ(Y, N₃)` on a neighbourhood `N₃` does not change it.

This is the order of a rational section of an invertible sheaf along the special fibre of a
smooth scheme (Bosch, Lütkebohmert and Raynaud, *Néron Models*, 1990, §4.3, the definition of
`ord_ζ f` preceding Lemma 1, printed p. 104), taken at every point of the special fibre instead
of only at its generic points: when `c` is the quotient of a rational section by a local
generator, the order of `c` at `w` is the integer `n` such that `π^(-n)` times the section
extends to a generator near `w`. At a generic point `ζ` of the special fibre the two notions
agree.

The main theorem `exists_minimal_open` is the part of the construction of ω-minimal models that
concerns the special fibre (loc. cit., proof of Proposition 2 (i), printed p. 105, where `n₀` is
the minimum of the orders over the members of a weak Néron model, and Proposition 4). Suppose `Y`
is smooth and quasi-compact over `R` with nonempty special fibre, and that around every point `w`
an affine chart `N w` and a unit `c w` of the generic fibre over it are given, whose orders at
points of the special fibre do not depend on the chart. Then the orders attain a minimum `n₀` on
the special fibre, and the points of the generic fibre together with the points of the special
fibre of order `n₀` form an open subset `U` of `Y`. In the intended application, `c w` is the
determinant comparing a translation-invariant frame of the top differential forms of the generic
fibre with a local frame of the top relative differential forms of `Y` over `R`.

## Declarations

Namespace `Langlands.AlgebraicGeometry.SmoothDvrUnitOrder`. Throughout, `R` is a discrete
valuation ring with fraction field `K` and `Y : Over (Spec R)`.

- Instance `isOpenImmersion_specGenericFibreInclusion`: `Spec K → Spec R` is an open immersion.
- `genericFibre K Y` (abbreviation): the scheme `pullback Y.hom (specGenericFibreInclusion R K)`.
- `genericInclusion K Y` (abbreviation): its first projection to `Y.left`.
- `opensRange_specGenericFibreInclusion`: the image of `Spec K` in `Spec R` is the basic open
  of `π`.
- `opensRange_genericInclusion`: the image of the generic fibre in `Y` is the basic open of the
  global section `pullSec Y π`.
- `mem_basicOpen_pullSec_iff`: a point lies in that basic open iff it does not map to the closed
  point of `Spec R`.
- `isLocalization_app`: for an affine open `N`, the map `Γ(Y, N) → Γ(Y_K, j⁻¹N)` is a
  localization away from `resSec Y π N`, the restriction of `π` to `N`.
- `genPi K Y π N` (abbreviation): the image of `π` in `Γ(Y_K, j⁻¹N)`; `isUnit_genPi`: it is a
  unit; `genPiUnit K Y hπ N` (abbreviation): that unit.
- Restriction lemmas: `resSec_map`, `map_app`, `map_genPi`, `map_genPiUnit`,
  `map_genPiUnit_zpow`, `map_map_apply`, `map_order_eq` (restricting an order equation to a
  smaller open).
- `not_isUnit_resSec`: on an open containing a point of the special fibre, the restriction of `π`
  is not a unit.
- `mem_primeIdealOf_iff`: for an affine open `N ∋ w` and `f ∈ Γ(Y, N)`, `f` lies in the prime
  ideal of `w` iff `w` is not in the basic open of `f`.
- `IsOrderAt K Y hπ c w n` (definition, a `Prop`): for `c ∈ Γ(Y_K, j⁻¹N)`, there are an affine
  open `N' ⊆ N` containing `w` and a unit `u` of `Γ(Y, N')` such that the restriction of `c` to
  `j⁻¹N'` equals `genPiUnit^n · j(u)`.
- `exists_affine_nbhd`: every open neighbourhood of a point contains an affine one.
- `zpow_eq_of_mul_eq` and `isOrderAt_unique` (`Y` flat over `R`): uniqueness of the order at a
  point of the special fibre.
- `IsOrderAt.exists_nhds`: an order at `w` is an order at every point of an open neighbourhood
  of `w`.
- `IsOrderAt.of_eq_mul`: change of chart. If the restrictions of `c₁` and `c₂` to `j⁻¹N₃` differ
  by the factor `j(v)` for a unit `v` of `Γ(Y, N₃)` and `w ∈ N₃`, then an order of `c₂` at `w` is
  an order of `c₁` at `w`.
- `exists_isOrderAt` (`Y` smooth over `R`): existence of the order of a unit of `Γ(Y_K, j⁻¹N)`,
  `N` affine, at a point of `N` in the special fibre.
- `exists_min_isOpen`: in a compact space, a function `f : X → ℤ` that is locally constant along
  a nonempty closed subset `F` attains a minimum `n₀` on `F`, and
  `{x | x ∈ F → f x = n₀}` is open.
- `exists_minimal_open` (`Y` smooth and quasi-compact over `R`): with the special fibre nonempty,
  charts `N w` (affine, `w ∈ N w`), units `c w` of `Γ(Y_K, j⁻¹(N w))`, and the hypothesis that an
  order of `c w` at a special point `x ∈ N w'` is an order of `c w'` at `x`, there are an open
  `U` of `Y` and `n₀ : ℤ` such that `U` contains every point of the generic fibre, `U` contains a
  point of the special fibre, and for every point `w` of the special fibre and every order `n` of
  `c w` at `w`, `n₀ ≤ n`, with `w ∈ U` iff `n = n₀`.

## Proofs

`opensRange_specGenericFibreInclusion`: `K` is the localization of `R` away from `π`
(`isLocalizationAway_fractionRing_of_dvr`), and the range of `Spec R[1/π] → Spec R` is the basic
open of `π` (`PrimeSpectrum.localization_away_comap_range`). `opensRange_genericInclusion`
pulls this back along `Y.hom` (`Scheme.Hom.opensRange_pullbackFst`,
`Scheme.preimage_basicOpen_top`). `mem_basicOpen_pullSec_iff` is
`SmoothDvrGlobalSections.mem_basicOpen_scalar_iff`. `isLocalization_app` is
`isLocalization_app_of_opensRange_eq` from `DvrStableNormalization.GenericFibre`, applied to the
open immersion `j` whose range is the basic open of `π`.

`isUnit_genPi`: the basic open of `j^*(π)` in `Y_K` is the preimage of the basic open of `π`,
which is all of `Y_K`; a section is a unit on its own basic open
(`RingedSpace.isUnit_res_basicOpen`), and units restrict to units.

`not_isUnit_resSec`: if the restriction of `π` to `N` were a unit, the basic open of `π` would
contain `N` (`Scheme.basicOpen_of_isUnit`, `Scheme.basicOpen_res`), hence the special point.
`mem_primeIdealOf_iff`: the stalk at `w` is the localization of `Γ(Y, N)` at the prime of `w`
(`IsAffineOpen.isLocalization_stalk`), and `f` lies in the prime iff its germ is not a unit
(`IsLocalization.AtPrime.isUnit_to_map_iff`, `Scheme.mem_basicOpen`).

`zpow_eq_of_mul_eq`, `isOrderAt_unique`: two witnesses at `w` are restricted to a common affine
neighbourhood `N₃` (`map_order_eq`), giving `π^n · u = π^m · v` in `Γ(Y_K, j⁻¹N₃)` with units
`u, v` of `Γ(Y, N₃)`. As `π` is a non-zero-divisor of `Γ(Y, N₃)` (`resSec_mem_nonZeroDivisors`,
from flatness) and not a unit (`not_isUnit_resSec`), `UniformizerUnitOrder.zpow_injective` gives
`n = m`.

`IsOrderAt.of_eq_mul`: restrict the witness for `c₂` and the relation between `c₁` and `c₂` to an
affine neighbourhood of `w` inside `N' ∩ N₃`; the product of the restricted unit `u` and the
restricted `v` is the new witness.

`exists_isOrderAt`: let `P` be the prime of `Γ(Y, N)` at `w`; it contains `π` because `w` is on
the special fibre. `Γ(Y, N)` is a smooth `R`-algebra (`smooth_openAlgebra`), so by
`UniformizerUnitOrder.isDomain_and_prime_of_smooth` the stalk at `w`, which is the localization
at `P`, is a domain in which `π` is prime. `UniformizerUnitOrder.exists_zpow_mul` gives `n` and
`s, t ∉ P` with `t · c = s · π^n` in `Γ(Y_K, j⁻¹N)`. On `N' = D(s · t)`, an affine open
neighbourhood of `w` inside `N`, both `s` and `t` restrict to units, and restricting the equation
gives `c = π^n · j(s · t⁻¹)` on `j⁻¹N'`.

`exists_min_isOpen`: local constancy makes `f` continuous on `F`; `F` is compact, so `f` attains
a minimum `n₀` on it (`IsCompact.exists_isMinOn`). A point of `F` with value `n₀` has an open
neighbourhood on which the points of `F` have value `n₀`, and a point outside `F` has the open
neighbourhood `Fᶜ`.

`exists_minimal_open`: `Y` is compact because `Y → Spec R` is quasi-compact
(`QuasiCompact.compactSpace_of_compactSpace`). The special fibre `F` is closed, being the
complement of the basic open of `π`. Choose, by `exists_isOrderAt`, an order `ord w` of `c w` at
every `w ∈ F`. It is locally constant along `F`: near `x ∈ F` the witness of `ord x` for `c x` is
a witness at nearby `y ∈ F` (`IsOrderAt.exists_nhds`), the hypothesis transports it to `c y`, and
`isOrderAt_unique` identifies it with `ord y`. Then `exists_min_isOpen` gives `n₀` and the open
set `U = {w | w ∈ F → ord w = n₀}`, which contains the generic fibre and the point where the
minimum is attained; any order `n` of `c w` at `w ∈ F` equals `ord w` by uniqueness.
