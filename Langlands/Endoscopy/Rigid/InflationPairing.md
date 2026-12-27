# The rigid pairing on classes inflated from `H¹(F, S)`

Module: `Langlands.Endoscopy.Rigid.InflationPairing`, namespace `Langlands.Endoscopy.Rigid`.

Let `F` be a nonarchimedean local field of characteristic `0` with separable closure `K`,
`[Z → S]` an object of Kaletha's category `𝒯` (`X : TorusObject F` with `X.IsValid K`), and
`ι` a family of isomorphisms `Ȳ_{+,tor} → H¹(u → W, Z → S)` with the properties of
Theorem 4.8 of T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`), recorded as `IsKalethaTorusFamily`. The
pairing `torusPairing` of `H¹(u → W, Z → S)` with `[Ŝ̄]⁺` (Kaletha, Corollary 5.4 for tori) is
`⟨x, ṡ⟩ = ṡ(ι⁻¹(x))`. This module proves that on the image of the inflation
`H¹(F, S) → H¹(u → W, Z → S)` from Kaletha's exact sequence (3.5), p. 573, specialized to `G = S`,
this pairing is the Tate–Nakayama pairing of
`H¹(F, S)` with the character `κ` of `X_*(S)` obtained from `ṡ` through
`X_*(S) → X_*(S̄) → Ȳ_+`. This is the compatibility of Theorem 4.8 with the Tate–Nakayama
isomorphism for objects `[1 → S]`, carried to `[Z → S]` by the functoriality of Theorem 4.8.

## The object `[1 → S]`

- `trivialTorusObject S`: the object `[1 → S]`, presented as `torusTorsionObject S 1` (the
  quotient of `S` by its `1`-torsion, with `q` the multiplication by `1`).
- `trivialTorusObject_pointSubgroup`: its subgroup of `K`-points is trivial
  (`torusTorsion_ker` with exponent `1`).
- `latticeMap_trivialTorusObject`: its `q_*` is the identity of `X_*(S)` (`latticeMap_mul`).
- `trivialTorusObjectHom S Z`: the trivial homomorphism from the `1`-torsion of `S` to a group
  scheme `Z`, `toUnit ≫ η`.
- `trivialTorusObjectHom_comp`: for every `z : Z → S`, the inclusion of the `1`-torsion
  followed by the identity of `S` equals the trivial homomorphism followed by `z`. So
  `(𝟙 S, q)` with this homomorphism is a morphism `[1 → S] → [Z → S]` of `𝒯`. Proof: both
  sides are the unit on every point. On the left a point of the `1`-torsion is killed by
  multiplication by `1` (`mem_range_kernelι_iff`, `points_multiplication`). On the right the
  composite factors through the unit (`comp_toUnit`, `IsMonHom.one_hom`). Then
  `GroupScheme.hom_ext_points` concludes.

## Torsion in `Ȳ_+`

- `latticeMap_mem_augmentationImage`: `q_*` maps the kernel of `X_*(S) → X_*(S)_Γ` (spanned
  by the `σ y - y`) into `I Y ⊆ X_*(S̄)` (`augmentationImage_eq_map`).
- The comparison uses `ybarPlus_mk_latticeMap_mem_torsion` from
  `Langlands.Endoscopy.Rigid.TorusIotaSurjective`. If `λ ∈ X_*(S)` has torsion image in
  `X_*(S)_Γ`, then `q_* λ` has torsion image in `Ȳ_+`.

## The comparison

`torusPairing_schemeInflation`: let `inv` be the local invariant (`hinv`), `ι` a family with
`IsKalethaTorusFamily inv W ι`, `x ∈ H¹(F, S)` locally constant (`TorusH1 F K X.S`),
`ṡ : TorusDualPlus X`, and `κ` a fixed character of `X_*(S)` with
`κ(λ) = ṡ(q_* λ mod I Y)` for all `λ`. If `v` is the Tate–Nakayama value of `x` against `κ`
(`HasTorusValue F K X.S κ x v`), then `torusPairing ι X hX (schemeInflation W X.z x) ṡ = v`.

Proof.

1. Let `d : H¹(F, S) ≃ (X_*(S)_Γ)_tor` be the local class map (`exists_isTorusClassMap`).
   Its defining property (`IsTorusClassMap`) gives `v = κ(d x)` (`torsionRestriction`).
   Choose `λ ∈ X_*(S)` representing `ξ = d x`.
2. Choose an open normal subgroup `N` of `Γ` acting trivially on `X_*(S)`
   (`exists_openNormalSubgroup_fixing`), the level `i = (N, 1)` and a fundamental cocycle
   `c` of its field (`Level.exists_isFundamentalCocycle_invariant`). By
   `IsTorusClassMap.tateNakayama`, `x` is the class of the Tate–Nakayama cochain `c ∪ λ`.
3. In `Ȳ_+([1 → S])` the class `y₀` of `λ` is torsion, and in `Ȳ_+([Z → S])` so is the
   class `y'` of `q_* λ` (`ybarPlus_mk_latticeMap_mem_torsion`). The field `tateNakayama` of
   `IsKalethaTorusFamily`, for `[1 → S]`, gives `ι(y₀) = infl([c ∪ λ]) = infl(x)`. The field
   `natural`, for the morphism `[1 → S] → [Z → S]` above, gives that `ι(y')` is the image of
   `ι(y₀)`.
4. The image of the inflation of `x` under the map induced by `𝟙 S` is the inflation of `x`
   in `H¹(u → W, Z → S)`: both are represented by the inflated cocycle `c ∪ λ`
   (`inflation_eq_mk`), and the identity of `S` acts as the identity on `K`-points. So
   `ι(y') = infl(x)`, and `⟨infl(x), ṡ⟩ = ṡ(y') = κ(λ) = κ(ξ) = v`.
