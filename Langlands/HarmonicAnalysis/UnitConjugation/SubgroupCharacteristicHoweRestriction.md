# Conic restriction for distributions invariant under a subgroup of units

The module `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicHoweRestriction`
proves the lattice restriction and cutoff steps of the extension of Howe's theorem for
distributions on an algebra `A` that are invariant under conjugation by a subgroup `Γ` of `Aˣ`
only. The Library proves these steps as `characteristicHoweRestriction` (module
`Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicHoweRestriction`) for distributions
invariant under all of `Aˣ`. Its proof conjugates only by units under which the distribution
is invariant, and its cutoffs (the characteristic sublevels) are stable under all of `Aˣ`. The
module repeats it with `IsSubgroupConjugationInvariant Γ` in place of `IsConjugationInvariant`,
`subgroupVanishingOnLatticeCosets Γ` in place of `vanishingOnLatticeCosets`,
`subgroupInvariantSupportedIn Γ` in place of `invariantSupportedIn` and
`SubgroupCharacteristicConicFiniteness Γ F` in place of `CharacteristicConicFiniteness F`
(module `Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessStatement`).
For `Γ = ⊤` these are the Library's notions. The intended case is the group of units in an open
subgroup of finite index of the unit group of the centralizer of a semisimple element, as in the
descent for the subgroups `det⁻¹(N)` of `GL_n(F)`.

Notation. `conjugationSaturation ω` is the union of the conjugates `u ω u⁻¹` over all units
`u ∈ Aˣ`. `subgroupInvariantSupportedIn Γ ω` is the space of `Γ`-invariant distributions
vanishing on every test that vanishes on the closure of `conjugationSaturation ω`; the
saturation is under all of `Aˣ`, not under `Γ`. `subgroupVanishingOnLatticeCosets Γ L hLo hLc B`
is the space of `Γ`-invariant distributions vanishing at the indicators
`latticeCosetTest L hLo hLc x` of the cosets `x + L` with `x ∈ B`.
`restrictToLatticeTests L` restricts a distribution to the tests invariant under translation by
`L`. `characteristicSize F x` is the Library's characteristic size of `x` (the largest norm of the
subleading coefficients of the characteristic polynomial of left multiplication by `x` over `F`,
each raised to the reciprocal of its degree), `characteristicCone F δ` is the set of
`x` with `characteristicSize F x < δ ‖x‖` and `characteristicSublevel F n` the set of `x` with
`characteristicSize F x ≤ n + 1`.

## Auxiliary results

All of these except `subgroupHoweRestrictionFromCutoffs` and
`subgroupCharacteristicExhaustion` are public restatements of private lemmas of the Library's
modules `HoweRestriction`, `CharacteristicExhaustion` and `CharacteristicHoweRestriction`, with
the same proofs; those two are the Library's `howeRestrictionFromCutoffs` and
`characteristicExhaustion` with invariance under `Γ`.

- `exists_eq_of_eventually_eval_eq_of_finiteDimensional W a b h`: for a complex vector space
  `V`, a finite-dimensional subspace `W` of its dual, `a : W` and a sequence `b : ℕ → W` such that
  for every `v : V` the values `(b n) v` eventually equal `a v`, some `b n` equals `a`.
- `subgroupHoweRestrictionFromCutoffs Γ L hLo hLc B hfin U hU hInv hSaturation hExhaust hCoset T
  hT`: let `A` be a topological ring, `Γ ≤ Aˣ`, `L` a compact open additive subgroup and
  `B ⊆ A`. Assume that the image of `subgroupVanishingOnLatticeCosets Γ L hLo hLc B` under
  `restrictToLatticeTests L` is finite-dimensional (`hfin`), and that `U : ℕ → Set A` consists of
  clopen sets (`hU`), each stable under conjugation by every element of `Γ` (`hInv`), each
  contained in the closure of `conjugationSaturation ω` for some compact `ω` (`hSaturation`),
  every compact set lies in `U n` for all large `n` (`hExhaust`), and for `x ∈ B` the coset
  `x + L` lies in `U n` or is disjoint from it according as `x ∈ U n` or not (`hCoset`). Then
  every `T ∈ subgroupVanishingOnLatticeCosets Γ L hLo hLc B` has the same restriction to
  `L`-invariant tests as some `T' ∈ subgroupInvariantSupportedIn Γ ω` with `ω` compact.
- `continuous_characteristicSize_real`: for a finite-dimensional normed algebra `A` over a
  complete nontrivially normed field `F`, `x ↦ characteristicSize F x` is continuous as a real
  function.
- `characteristicSublevel_isClopen n`: with `F` moreover ultrametric, each
  `characteristicSublevel F n` is clopen.
- `characteristicSublevel_eventually_subset hK`: for `F` complete, every compact `K ⊆ A` lies in
  `characteristicSublevel F n` for all large `n`.
- `characteristicSublevel_subset_closure_saturation hUnit n`: for any nontrivially normed field
  `F`, if `{x | characteristicSize F x ≤ 1}` lies in `conjugationSaturation ω` for a compact `ω`
  (`hUnit`), then each `characteristicSublevel F n` lies in the closure of
  `conjugationSaturation ω'` for some compact `ω'` (namely `a⁻¹ ω` with `‖a‖ < 1 / (n + 1)`).
- `subgroupCharacteristicExhaustion Γ d δ hUnit hd hδ L hLo hLc`: let `F` be complete,
  nontrivially normed and ultrametric, `A` a finite-dimensional normed `F`-algebra whose norm is
  proper and ultrametric, `Γ ≤ Aˣ`, `1 < ‖d‖`, `0 < δ`, `L` a compact open additive subgroup, and
  `hUnit` as above. Then there is `b > 0` such that for every `t ≥ b`, writing
  `B = {x | t < ‖x‖ ∧ x ∉ characteristicCone F δ}`: if the image of
  `subgroupVanishingOnLatticeCosets Γ L hLo hLc B` under `restrictToLatticeTests L` is
  finite-dimensional, then every distribution in that space has the same restriction to
  `L`-invariant tests as some `T' ∈ subgroupInvariantSupportedIn Γ ω` with `ω` compact. The
  cutoffs are the characteristic sublevels, which are stable under conjugation by all units;
  the Library's `largeCharacteristicCoset` gives `b`.
- `latticeCosetTest_eq_zero_of_le hLM hLo hLc hMo hMc T x hT`: in a topological additive group,
  for compact open subgroups `L ≤ M`, a distribution `T` vanishing at the indicators of `x + l + L`
  for all `l ∈ M` vanishes at the indicator of `x + M`.

## Main statement

`SubgroupCharacteristicHoweRestrictionStatement Γ d` has the parameters: types `F` and `A`
(both implicit), `[NontriviallyNormedField F]`, `[NormedRing A]`, `[NormedAlgebra F A]`,
`[FiniteDimensional F A]`, `[IsUltrametricDist A]`, a subgroup `Γ : Subgroup Aˣ` and `d : F`.
It asserts: if `{x | characteristicSize F x ≤ 1}` lies in `conjugationSaturation ω` for some
compact `ω`, `SubgroupCharacteristicConicFiniteness Γ F` holds and `1 < ‖d‖`, then there is
`δ > 0` such that for every compact open additive subgroup `L` and every distribution `T` on `A`
invariant under conjugation by `Γ` for which some `b > 0` gives
`T (latticeCosetTest L hLo hLc x) = 0` whenever `b < ‖x‖` and `x ∉ characteristicCone F δ`, there
are a compact open additive subgroup `M ⊇ L`, a compact `ω` and
`T' ∈ subgroupInvariantSupportedIn Γ ω` with
`restrictToLatticeTests M T' = restrictToLatticeTests M T`.

`subgroupCharacteristicHoweRestriction Γ d` proves the statement under the additional
hypotheses `[CompleteSpace F]`, `[IsUltrametricDist F]` and `[ProperSpace A]`. As in the Library
version, `δ` is the cone parameter of `SubgroupCharacteristicConicFiniteness Γ F`, which gives
an enlarged lattice `M ⊇ L` with finite-dimensional restriction spaces for every bound. For
`x` of large norm outside the cone, every point of `x + M` is again of large norm and outside the
cone (`largeCharacteristicCoset`), so `latticeCosetTest_eq_zero_of_le` turns the vanishing at
the cosets of `L` into vanishing at the cosets of `M`; `subgroupCharacteristicExhaustion` then
gives `T'`.

## Source

The argument is Harish-Chandra's lattice restriction and cutoff steps in his extension of Howe's
theorem: [Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*,
§§11.1–11.2, pp. 58–62](https://doi.org/10.1090/ulect/016). There the distributions are invariant
under the whole group; the restriction to a subgroup `Γ` of units is the observation that the
argument only conjugates by elements under which the distribution is invariant and that the
cutoffs are stable under all units.
