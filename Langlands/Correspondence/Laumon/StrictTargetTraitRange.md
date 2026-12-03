# Subrings of the strict end ring containing the branch of a henselian trait

Notation is that of [the structure of the strict end ring](StrictTargetTraitStructure.md):
`R = endRing κ` is the end ring of a field `κ` with uniformizer `t` (`endUniformizer κ e`, the
same power series for every end `e`), `R^nr = endStrictRing κ` the strict end ring,
`endStrictRingHom κ : R → R^nr` the inclusion, and `strictConstantsHom κ` the inclusion of the
field of constants `C = endConstants κ` into `R^nr`. The chart coordinate
`endChartCoordinate κ e : κ[x] → R` sends `x` to `t`.

The module `Langlands.Correspondence.Laumon.StrictTargetTraitRange` proves that `R^nr` has no
proper strictly henselian local subring containing the branch of a henselian trait. Precisely,
for a finite field `κ`, a subfield `k → κ` and a branch `a ∈ κ`, a local injection
`φ : A → R^nr` from a strictly henselian local ring is surjective as soon as the branch map
`k[x] → R^nr`, `x ↦ a + t`, factors through `φ` (`surjective_of_comp_eq_branch`). The module
[the strict target traits as strict localizations](FourierStrictTargetLocalization.md) uses this
to identify `Spec R^nr` with a strict localization.

## The end ring and its chart coordinate

These results hold for an arbitrary field `κ`.

- `endStrictRingHom_injective`: `R → R^nr` is injective, since it is the restriction of the
  injective field map `endUnramifiedInclusion κ`.
- `isLocalHom_endStrictRingHom` (instance): `R → R^nr` is local. A non-unit of `R` is a multiple
  of the uniformizer, because `R` is a discrete valuation ring with irreducible element `t`
  (`endTraitHenselization`), and `t` lies in the maximal ideal of `R^nr`
  (`strictUniformizer_mem_maximalIdeal`).
- `endChartCoordinate_injective`: `κ[x] → R` is injective; its composite with the injective map
  to power series (`endPowerSeriesHom_endChartCoordinate`) is the inclusion of polynomials into
  power series.
- `comap_endChartCoordinate_maximalIdeal`: the chart coordinate pulls the maximal ideal of `R`
  back to `(x)`, since an element of `R` is a unit exactly when its residue, the constant
  term, is nonzero (`isUnit_iff_endResidue_ne_zero`, `endResidue_endChartCoordinate`).
- `eval₂RingHom_branch_eq`: for a subfield `k → κ` and `a ∈ κ`, the branch map
  `k[x] → R`, `x ↦ a + t`, is the base change `k[x] → κ[x]`, followed by the substitution
  `x ↦ x + a` and the chart coordinate. Both sides agree on constants and on `x`.
- `eval₂RingHom_branch_injective`: the branch map is injective, as a composite of injective
  maps (Taylor expansion `Polynomial.taylor a` is injective).
- `endChartCoordinate_mem_of_mem`: for a ring map `ι : R → B` and a subring `S ⊆ B` containing
  the images of the constants and of `t`, the image of `κ[x]` under `ι` lies in `S`. This is
  induction over monomials.
- **`mem_range_of_endChartCoordinate_mem_range`**: let `B` and `A` be henselian local rings,
  `ι : R → B` a local map and `φ : A → B` a local injection whose image contains the image of
  `κ[x]` under `ι`. Then the image of `φ` contains the image of `ι`. The image `H` of `φ` is
  isomorphic to `A`, so it is a henselian local ring, and the inclusion `H → B` is local. The
  map `κ[x] → H` pulls the maximal ideal back to `(x)`, so the universal property of `R` as the
  henselization of `κ[x]` at `x = 0` (`endTraitHenselization`) gives a local map `ψ : R → H`
  compatible with the chart coordinate. Both `ψ` followed by `H → B` and `ι` are local maps
  `R → B` compatible with the chart coordinate, so they agree by the uniqueness part of the
  same universal property.

## Finite fields

From here on `κ` is finite and `k → κ` is a field map.

- `natCast_card_endStrictRing`: the cardinality of `κ` vanishes in `R^nr`, as it does in `κ`
  (`FiniteField.cast_card_eq_zero`).
- `mem_range_of_pow_card_pow_eq_self`: let `φ : A → R^nr` be an injection from a strictly
  henselian local ring and `d > 0`. Every `y ∈ R^nr` with `y ^ (|κ| ^ d) = y` lies in the image
  of `φ`. This is `mem_range_of_pow_eq_self` of
  [the splitting module](../../CommutativeAlgebra/StrictlyHenselianSplitting.md) with
  `q = |κ| ^ d`; `q` vanishes in `A` because `φ` is injective and `q` vanishes in `R^nr`.
- `strictConstantsHom_mem_range`: the constants of `R^nr` lie in the image of every such `φ`.
  A nonzero constant `c` satisfies `c ^ (|κ| ^ d - 1) = 1` for some `d > 0`
  (`endConstants_pow_eq_one`), hence `c ^ (|κ| ^ d) = c`.
- `endStrictRingHom_endConstantHom_mem_range`: the elements of `κ ⊆ R ⊆ R^nr` lie in the image
  of every such `φ`, since `c ^ |κ| = c` in `κ` (`FiniteField.pow_card`).
- **`surjective_of_comp_eq_branch`**: let `φ : A → R^nr` be a local injection from a strictly
  henselian local ring, `τ : k[x] → A` a ring map, `a ∈ κ` and `e` an end, such that `φ ∘ τ` is
  the branch map `x ↦ a + t` followed by `R → R^nr`. Then `φ` is surjective. The elements of `κ`
  lie in the image, hence so does `t = φ(τ(x)) - a`. By `endChartCoordinate_mem_of_mem` the
  image of `κ[x]` lies in the image of `φ`, and by `mem_range_of_endChartCoordinate_mem_range`
  so does the image of `R`. The constants lie in the image by `strictConstantsHom_mem_range`,
  and `R^nr` is generated as a ring by the images of `R` and of the constants (`mem_closure`,
  from `endStrictRing_eq_closure`).

The section on finite fields raises `maxHeartbeats` to 1000000 and
`synthInstance.maxHeartbeats` to 200000: elaboration over `R^nr`, a subring of an intermediate
field of a separable closure, exceeds the default limits.
