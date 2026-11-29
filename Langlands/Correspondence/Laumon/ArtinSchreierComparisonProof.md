# Artin–Schreier cohomology of affine schemes

`Langlands.Henniart.Laumon.affineArtinSchreierCohomology` proves
`AffineArtinSchreierCohomologyStatement`. Let `p` be a prime, `B` a commutative ring with
`(p : B) = 0` and `Z = Spec B`. Then `H⁰(Z_ét, ℤ/p)` is the kernel of `x ↦ xᵖ − x` on `B`. The
class map `B → H¹(Z_ét, ℤ/p)` is surjective with kernel `(F − 1)B`. The groups `Hᵠ(Z_ét, ℤ/p)`
vanish for `q ≥ 2`, and the class map is natural in `B`.
[Statement and definitions](ArtinSchreierComparison.md)

The proof follows Katz (1986), (1.4.5), p. 80. It uses the long exact cohomology sequence of
weil-conjectures's Artin–Schreier sequence `0 → Ker ℘ → 𝔾_a → 𝔾_a → 0` on `Z` (its
`artinSchreierSequence_shortExact`) together with `H¹(Z_ét, 𝔾_a) = 0`. Throughout,
`℘(x) = xᵖ − x`, and `constantZModIsoKernelGaArtinSchreier : ℤ/p ≅ Ker ℘` identifies the first
term. An element `b ∈ B` is read as a global section of `𝔾_a` through `ΓSpecIso` and
`Sheaf.H.equiv₀` at the terminal étale object `Scheme.isTerminalEtale`.

## General lemmas

For sheaves of abelian groups on any site:

- `sheafH_map_zero_injective`: a monomorphism induces an injective map on `H⁰`. The proof
  transports along Mathlib's `Abelian.Ext.addEquiv₀` and uses `Sheaf.H.addEquiv₀_map`.
- `sheafH_map_zero_apply`: the zero morphism induces the zero map.
- `sheafH_map_bijective_of_iso` and `sheafH_map_inv_bijective`: an isomorphism and its inverse
  induce bijections.

## Clause 1: invariants

- `artinSchreierInvariantsMap_injective`: the inclusion `constantZModToGaSheaf : ℤ/p ⟶ 𝔾_a` is
  `ℤ/p ≅ Ker ℘` followed by the kernel inclusion
  (`constantZModIsoKernelGaArtinSchreier_hom_comp_ι` in
  [`ArtinSchreierPullback`](ArtinSchreierPullback.md)), so it is a monomorphism and the induced
  map on `H⁰` is injective. `Sheaf.H.equiv₀` and `ΓSpecIso` are bijective.
- `artinSchreierInvariantsMap_range`: if `a` comes from `H⁰(Z_ét, ℤ/p)`, then `℘` kills its image
  in `H⁰(Z_ét, 𝔾_a)`. This follows from weil-conjectures's
  `constantZModToGaSheaf_comp_gaArtinSchreier` and the naturality `Sheaf.H.equiv₀_naturality`,
  and transported through the ring isomorphism `ΓSpecIso` it gives `aᵖ − a = 0`. Conversely, if
  `aᵖ − a = 0`, the section `a` of `𝔾_a` lies in the kernel of `H⁰(℘)`. Exactness of
  `H⁰(Ker ℘) → H⁰(𝔾_a) → H⁰(𝔾_a)` (weil-conjectures's `Sheaf.H.exact_map_map`) lifts it to
  `H⁰(Ker ℘)`, and `(ℤ/p ≅ Ker ℘)⁻¹` carries the lift to `H⁰(Z_ét, ℤ/p)`.

## Clause 2: the degree-one class

`artinSchreierCohomologyClass_eq_δSections` unfolds the class map. It is the connecting map
`Sheaf.H.δSections` on sections over the terminal object, followed by `(ℤ/p ≅ Ker ℘)⁻¹` on `H¹`,
and holds by `rfl`. `Sheaf.H.δSections`, `Sheaf.H.ker_δ` and `Sheaf.H.surjective_δ` are in
weil-conjectures's `WeilConjectures/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean`.

- `artinSchreierCohomologyClass_surjective`: `H¹(Z_ét, 𝔾_a) = 0` by weil-conjectures's
  `Scheme.subsingleton_sheafH_gaSheaf_of_isAffine`, so `Sheaf.H.surjective_δ` makes `δSections`
  surjective onto `H¹(Ker ℘)`. The map on `H¹` induced by `(ℤ/p ≅ Ker ℘)⁻¹` is bijective.
- `artinSchreierCohomologyClass_ker`: the kernel of `δSections` is the image of `℘` on sections
  over the terminal object (`Sheaf.H.ker_δ`). Since the map on `H¹` is injective, the kernel of
  the class map is `{b : (ΓSpecIso)⁻¹ b ∈ ℘(Γ(Z, 𝒪))}`, which `ΓSpecIso` identifies with the image
  `artinSchreierRange p B hB` of `x ↦ xᵖ − x` on `B`.

## Clause 3: higher vanishing

`subsingleton_sheafH_constantZMod_Spec` applies weil-conjectures's
`Scheme.subsingleton_sheafH_constantZMod_of_isAffine` to `Spec B`, with
`natCast_eq_zero_Γ_Spec` supplying `p = 0` in `Γ(Spec B, 𝒪)`.

## Clause 4: naturality

`constantZModPullback_artinSchreierCohomologyClass`: let `φ : B → C` be a ring map and
`g = Spec φ`. `constantZModPullback_map_δSucc` in
[`ArtinSchreierPullback`](ArtinSchreierPullback.md) rewrites the pullback of the class of `b` as
`(ℤ/p ≅ Ker ℘)⁻¹` applied to the connecting map of the Artin–Schreier sequence of `Spec C`. The
argument of that connecting map is the image of the section `b` under `H⁰(Spec B, 𝔾_a) →
H⁰(Spec C, 𝔾_a)`. By `equiv₀_map_upperStarGaSheafToGaSheaf_cohomologyMap` that image is
`g.appTop` applied to `(ΓSpecIso B)⁻¹ b`. Mathlib's naturality `Scheme.ΓSpecIso_inv_naturality`
identifies this with `(ΓSpecIso C)⁻¹ (φ b)`. So the result is the class of `φ b`.

## The closing theorem

`affineArtinSchreierCohomology : AffineArtinSchreierCohomologyStatement.{u}` assembles the six
components of the statement: injectivity and range of the invariants map, surjectivity and kernel
of the class map, higher vanishing and naturality. Under `#print axioms` it depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Sources

- Katz, *Local-to-global extensions of representations of fundamental groups*,
  `katz-1986-local-to-global-extensions`, SHA-256
  `de5a870ed52f6b0c66235cb4a5e6a3c4158b89ea8bd7f77f977b63d95694057b`, (1.4.5), p. 80.
  [Published article](https://www.numdam.org/item/10.5802/aif.1069.pdf)
- weil-conjectures, commit `a25955cde4f85f67bef3149a6efc3efe20c22132`, for the Artin–Schreier
  sequence, the vanishing of `H¹` of `𝔾_a` and of higher cohomology of `ℤ/p` on affine schemes,
  and the connecting maps on sections.
