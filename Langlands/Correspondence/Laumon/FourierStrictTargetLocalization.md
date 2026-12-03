# The strict target traits as strict localizations

Notation is that of [the strict target trait](StrictTargetTrait.md) and
[the Fourier trait restriction statement](FourierTraitRestriction.md): `R = endRing κ` is the
end ring of a field `κ` with uniformizer `t`, `R^nr = endStrictRing κ` the strict end ring, and
`endStrictTrait κ = Spec R^nr`. For a trait map `b : Spec R → Y`,
`fourierStrictTargetMap b : Spec R^nr → Y` is `b` precomposed with `Spec R^nr → Spec R`, and
`fourierStrictClosedPoint κ` is the geometric closed point of `Spec R^nr` in the field of
constants `C = endConstants κ` (algebraically closed for finite `κ`,
`isAlgClosed_endConstants`). The predicate `IsPointedFourierStrictTarget b` asserts that
`Spec R^nr` with this geometric point is the strict localization of `Y` at the image geometric
point `x`: there is an isomorphism `Spec R^nr ≅ Scheme.strictLocalization x` over `Y` sending
the closed geometric point to the canonical one (`Scheme.strictHenselizationEval x`).

The module `Langlands.Correspondence.Laumon.FourierStrictTargetLocalization` proves this
predicate for the branch traits of affine line charts. Let `κ` be a finite field, `k → κ` a
field map, `a ∈ κ` a branch, and `j : Spec k[x] → Y` an open immersion. Then the trait
`Spec R → Spec k[x] → Y` given by the branch map `x ↦ a + t` is a pointed strict target over
`Y`. Both target traits of Laumon's local Fourier transform are of this form:
`finiteFourierTargetTrait k κ a` at the finite point under `a`, and `infiniteFourierTargetTrait k`
at `∞'`.

The identification concerns only the strict trait `Spec R^nr`. The henselian trait `Spec R`
has residue field `κ`, while the finite point under `a` has residue field `k(a)`. When `κ` is
larger than `k(a)`, for example `k = 𝔽₂`, `κ = 𝔽₄` and `a = 0`, the henselian trait is not the
henselization of the target at that point, but the strict trait is still its strict
localization. Laumon 1987, (2.1.1), p. 151, describes the pointed strict henselization of a
henselian trait by extension of constants, and `Spec R^nr` is the pointed strict henselization
`S^nr` of SGA 7 XIII, (2.1.3)–(2.1.4), p. 100. These strict traits are the ones used in
Laumon 1987, (2.3.2.1)(iii), p. 160, and (2.3.3.1)(iii), p. 161.

## Strict localizations of a regular domain along an open immersion

**`exists_iso_strictLocalization_of_isOpenImmersion`**. Let `P` be a regular domain,
`j : Spec P → Y` an open immersion, `B` a strictly henselian local ring with an injection
`β : P → B`, and `ρ : B → Ω` a local map to a separably closed field. Let `x` be the geometric
point `Spec Ω → Spec B → Spec P → Y`. Suppose that `φ` is surjective for every local injection
`φ : A → B` from a strictly henselian local ring and every ring map `τ : P → A` with
`φ ∘ τ = β`. Then there is an isomorphism `Spec B ≅ Scheme.strictLocalization x` whose
composite with `Scheme.strictLocalizationToBase x` is `Spec β ≫ j` and which sends `Spec ρ` to
`Spec (Scheme.strictHenselizationEval x)`.

The proof uses the following weil-conjectures results on the strict localization
`Spec 𝒪^{sh}` of `Spec P` at `x`:

- `Scheme.exists_hom_strictLocalization_of_isStrictlyHenselianLocalRing` (universal property):
  since `B` is strictly henselian and `Spec ρ` sends the closed point to the closed point, there
  is a scheme map `Spec B → Spec 𝒪^{sh}` over `Spec P` compatible with the geometric points.
  It is `Spec φ` for a ring map `φ : 𝒪^{sh} → B` with `φ ∘ τ = β` and `ρ ∘ φ` the evaluation
  at the geometric point, where `τ = Scheme.toStrictHenselization x`.
- `Scheme.isUnit_iff_strictHenselizationEval_ne_zero`: an element of `𝒪^{sh}` is a unit exactly
  when its value at the geometric point is nonzero. Hence `φ` is local.
- `Scheme.isDomain_strictHenselization` (for a regular domain `P`) and
  `Scheme.isAlgebraic_strictHenselization`: `𝒪^{sh}` is a domain algebraic over `P`. A nonzero
  element of the kernel of `φ` would satisfy a nonzero polynomial over `P` and force the kernel
  of `φ ∘ τ = β` to be nonzero (`Ideal.comap_ne_bot_of_root_mem`). As `β` is injective, so
  is `φ`.

The hypothesis then makes `φ` bijective, hence an isomorphism. Finally the strict localization
of `Spec P` at `x` maps isomorphically onto that of `Y` at `x ≫ j`
(`Scheme.isIso_strictLocalizationMap_of_isOpenImmersion`), compatibly with the maps to the
bases and the geometric points (`Scheme.strictLocalizationMap_comp_strictLocalizationToBase`,
`Scheme.spec_map_strictHenselizationEval_comp_strictLocalizationMap`).

## The Fourier target traits

- `isLocalHom_strictConstantsResidueEquiv_symm_comp`: reduction `R^nr → R^nr/(t) ≅ C` is local,
  because the maximal ideal of `R^nr` is `(t)` (`maximalIdeal_endStrictRing`).
- `fourierStrictClosedPoint_eq`: `fourierStrictClosedPoint κ` is the spectrum of that
  reduction.
- **`isPointedFourierStrictTarget_of_isOpenImmersion`**: let `κ` be finite, `k → κ` a field
  map, `a ∈ κ`, `e` an end and `j : Spec k[x] → Y` an open immersion. The trait
  `Spec R → Spec k[x] → Y` given by the branch map `x ↦ a + t` is a pointed strict target.
  This is the general theorem with `P = k[x]` (a regular domain), `B = R^nr` (strictly
  henselian, `isStrictlyHenselianLocalRing_endStrictRing`), `β` the branch map followed by
  `R → R^nr` (injective by `endStrictRingHom_injective` and `eval₂RingHom_branch_injective`),
  and `ρ` the reduction to `C`. The surjectivity hypothesis is `surjective_of_comp_eq_branch`
  of [the subrings of the strict end ring](StrictTargetTraitRange.md).
- **`isPointedFourierStrictTarget_finiteFourierTargetTrait`**: for finite `κ`, a field map
  `k → κ` and `a ∈ κ`, the trait `finiteFourierTargetTrait k κ a` is a pointed strict target.
  It is by definition the branch map trait for the open immersion
  `(affineLine.isoSpecPolynomial k).inv`, an isomorphism.
- `infiniteFourierTargetTrait_eq`: `infiniteFourierTargetTrait k` is the branch map trait with
  `κ = k`, `a = 0` and the end `∞'`, followed by the chart
  `(affineLine.isoSpecPolynomial k).inv ≫ infinityChart (Spec k)` of the projective line with
  coordinate `1/x'`.
- **`isPointedFourierStrictTarget_infiniteFourierTargetTrait`**: for finite `k`, the trait
  `infiniteFourierTargetTrait k` is a pointed strict target. The chart is an open immersion
  (`isOpenImmersion_infinityChart`).

## Notes

The section on the Fourier target traits raises `maxHeartbeats` to 1000000 and
`synthInstance.maxHeartbeats` to 200000, for elaboration over `R^nr`.

At weil-conjectures commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for
`Scheme.exists_hom_strictLocalization_of_isStrictlyHenselianLocalRing`,
`Scheme.isIso_strictLocalizationMap_of_isOpenImmersion`, `Scheme.isDomain_strictHenselization`
and `Scheme.isAlgebraic_strictHenselization`.
