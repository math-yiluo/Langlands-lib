# The quasi-split scalar extensions at the identity and over split Galois extensions

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
§7.9.2, printed p. 275 (PDF p. 306), and Definition 7.11.1(2),
printed p. 278 (PDF p. 309). The 1 November 2024 corrections,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave these items unchanged.

## The statement

`QuasiSplitScalarExtensionComparisonStatement` quantifies over a field `k`, a
group `G` over `k` with affine structure morphism, a surjective integer
valuation `v` of `k` (`hv`) with Henselian valuation ring (`hH`), a proof
`hG : IsQuasiSplit G`, building data `B : IntegerValuationBuildingData v G`,
and a torus `Z : TorusCentralizerTorusData B.i` representing the centralizer
of the maximal split torus `B.S`. Let `E = quasiSplitScalarExtensions hv hH Z hG`
be the family of §7.9.2 embeddings `(E ℓ).embedding : B(G) → B(G_ℓ)`, one for
each finite separable extension `ℓ/k`, with target building data
`(E ℓ).target` for the integer-normalized valuation `(E ℓ).valuation` of `ℓ`
and ramification index `(E ℓ).ramificationIndex`. The statement is a
conjunction of two parts.

1. **The identity extension.** For every `x : B.ReducedBuilding`, the point
   `(E k).embedding x` is special for `(E k).target` exactly when `x` is
   special for `B`. Specialness is `IntegerValuationBuildingData.IsSpecialPoint`,
   that is, `KPApartmentData.IsSpecialBuildingPoint` of the apartment class
   of the building data. The member `E k` is the embedding for the identity
   extension `k/k`, which the quantifier of
   `IntegerValuationBuildingData.IsAbsolutelySpecial` (Definition 7.11.1(2))
   includes.
2. **Split finite Galois extensions.** Let `ℓ/k` be a finite Galois
   extension, `t : T → G` a maximal torus over `k` with `s : B.S → T` and
   `s ≫ t = B.i`, such that the base change `t_ℓ : T_ℓ → G_ℓ` is a maximal
   split torus (`hT`). Let `D` be an apartment class of `t_ℓ` for
   `IntegerValuation.order (E ℓ).valuation`, `C` a centralizer datum of
   `t_ℓ`, and `hω` the compatibility of `D` and `C` with `(E ℓ).valuation`.
   These assemble into building data
   `Bℓ := ⟨(E ℓ).target.isConnectedReductive, _, _, hT, D, C, hω⟩` of `G_ℓ`
   whose apartment class is `D`. Let `eS : (E ℓ).target.S ≅ T_ℓ` be an
   isomorphism of tori with `h : (E ℓ).target.i ≫ 𝟙 = eS ≫ t_ℓ`. Then a map
   `θ : B.ReducedBuilding → D.ReducedBuilding` satisfies
   `IsGaloisScalarExtension ℓ (E ℓ).valuation t B s D (E ℓ).ramificationIndex θ`
   exactly when
   `θ = (E ℓ).target.buildingComparison Bℓ eS (Iso.refl G_ℓ) h ∘ (E ℓ).embedding`.

Here `IntegerValuationBuildingData.buildingComparison` is the equivalence of
reduced buildings between two building data of the same group for the same
valuation. It is equivariant for the rational points, sends the apartment
chart to the apartment chart, and preserves and reflects specialness
(`isSpecialPoint_buildingComparison_iff`). Part 2 therefore says that the
member `E ℓ`, read on building data whose maximal split torus is `T_ℓ`, is
the unique map with the three properties of `IsGaloisScalarExtension`:
`G(k)`-equivariance for `rationalExtend k ℓ G`, an affine map from the
apartment of `B.S` into the apartment of `T_ℓ` whose linear part is
`(E ℓ).ramificationIndex` times `scalarExtensionDirection ℓ s`, and values
on the apartment fixed by every `k`-algebra automorphism of `ℓ`. In
particular every map with these properties is injective, and the family's
member does not depend, after this comparison, on the choices of splitting
field, pinning and building data that `quasiSplitScalarExtensions` makes
for this `ℓ`.

## Relation to the source

In §7.9.2 the source defines, for quasi-split `G` and a finite extension
`ℓ/k`, the embedding `B(G) → B(G_ℓ)` on the apartment of the maximally
split maximal torus `T`: it is affine, sends a Chevalley valuation (built
from a `k`-pinning) to the Chevalley valuation of the same pinning over `ℓ`,
and is `G(k)`-equivariant. When `ℓ/k` is Galois, its image of the apartment
consists of Galois-fixed points. The source measures both apartments with the
unique extension of the valuation of `k` to `ℓ`, so that the linear part is
the natural map `V(T) → V(T_ℓ)`. The Library measures the apartment over `ℓ`
with the integer-normalized valuation `(E ℓ).valuation`; distances over `ℓ`
are then multiplied by the ramification index, and so is the linear part. Part 2 identifies the family member with the
maps satisfying the Library's characterization `IsGaloisScalarExtension`,
which records these properties without reference to a pinning. For `ℓ = k`
the embedding of the source is the identity of `B(G)`; part 1 states the
consequence used for Definition 7.11.1(2), that the identity member of the
family preserves and reflects specialness, so that absolute specialness of a
point includes its ordinary specialness in `B(G)`.

The hypotheses on `T` agree with the source: since `G` is quasi-split, the
centralizer of `B.S` is a maximal torus, so a maximal torus `T` containing
`B.S` is this centralizer and `T_ℓ` is split when `ℓ` splits it. The
statement does not require `ℓ` to be the splitting field chosen by the
family.

This module states the result and does not prove it.
