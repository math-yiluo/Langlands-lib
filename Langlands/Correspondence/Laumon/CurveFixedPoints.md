# Fixed points of an endomorphism of a curve and their multiplicities

Module `Langlands.Correspondence.Laumon.CurveFixedPoints`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.Correspondence.Laumon.EulerPoincare`, for
`fixedPointStalkMap` and `fixedPointMultiplicity`, and
`Langlands.CommutativeAlgebra.DifferenceIdealUniformizer`. [Lean source](CurveFixedPoints.lean)

For an endomorphism `s` of a scheme `X` and a point `x` with `s(x) = x`, write
`s^♯ = fixedPointStalkMap s hx : 𝒪_{X,x} → 𝒪_{X,x}` and `I_x = (s^♯ a - a : a ∈ 𝒪_{X,x})` for the
difference ideal, so that `fixedPointMultiplicity s x` is the length of `𝒪_{X,x} ⧸ I_x`. A
*presentation of the fixed locus* is an equalizer `ι : E → Y`, in the category `Over S` of
schemes over `S`, of `𝟙 Y` and an endomorphism `s : Y ⟶ Y` over `S`: a fork `ι ≫ 𝟙 = ι ≫ s`
(`w`) that is a limit (`hι`). This is the form of weil-conjectures' `Correspondence.FixedLocus`
for a graph correspondence, whose first leg is `𝟙`.

The results are the local geometry behind `CurveAutomorphismLocalTermStatement` of
`Langlands.Correspondence.Laumon.EulerPoincare` (Raynaud 1965, §4, p. 136; Serre, *Local
Fields*, IV §1, pp. 61–62): finiteness of the support and of the multiplicities, the
uniformizer formula, the image of a presentation of the fixed locus, and the identification of
the local rings of that presentation with the quotients `𝒪_{X,x} ⧸ I_x`. They are stated for
arbitrary schemes, or for curves over an arbitrary field, wherever the proofs allow.

## Fixed points and field-valued points

Section `Scheme`: `X` is a scheme.

| Declaration | Statement |
|---|---|
| `isLocalHom_stalkSpecializes_of_eq h` | for `y = z`, the specialization map `𝒪_{X,z} → 𝒪_{X,y}` is local |
| `isLocalHom_fixedPointStalkMap s hx` (instance) | `s^♯` is a local homomorphism |
| `fromSpecStalk_comp_eq s hx` | `Spec 𝒪_{X,x} → X → X` (through `s`) equals `Spec s^♯` followed by `Spec 𝒪_{X,x} → X` |
| `specMap_comp_fromSpecStalk_injective h` | two local homomorphisms `𝒪_{X,x} → R` to a local ring giving the same morphism `Spec R → Spec 𝒪_{X,x} → X` are equal |
| `map_eq_zero_of_mem_maximalIdeal`, `mem_maximalIdeal_of_map_eq_zero` | for a ring map `ψ` from a local ring to a field: if `ψ` is local, it vanishes on the maximal ideal; any element in its kernel lies in the maximal ideal |
| `comp_eq_self_iff s g x hgx` | a point `g : Spec K → X` with values in a field `K`, centred at `x`, satisfies `g ≫ s = g` if and only if `s(x) = x` and `s^♯ a - a ∈ 𝔪_x` for all `a ∈ 𝒪_{X,x}` |
| `mem_range_iff_of_isLimit s ι w hι x` | for a presentation `ι : E → Y` of the fixed locus of `s` over `S`, a point `x` of `Y` lies in the image of `ι` if and only if `s(x) = x` and `s^♯ a - a ∈ 𝔪_x` for all `a` |
| `fixedPointMultiplicity_ne_zero_iff s x` | `fixedPointMultiplicity s x ≠ 0` if and only if `s(x) = x` and `s^♯ a - a ∈ 𝔪_x` for all `a`, that is, `I_x` is a proper ideal |

## The structure map at a point

Section `Structure`.

| Declaration | Statement |
|---|---|
| `stalkAlgebraMap f x` (definition) | for `f : X ⟶ Spec R`, the ring map `R ≅ Γ(Spec R, ⊤) → 𝒪_{Spec R, f(x)} → 𝒪_{X,x}`: the global sections of `Spec R`, their germ at `f(x)`, and the stalk map of `f` |
| `SpecMap_stalkAlgebraMap f x` | `Spec (stalkAlgebraMap f x) = (Spec 𝒪_{X,x} → X) ≫ f` |
| `stalkAlgebraMap_comp_fixedPointStalkMap f s hs hx` | if `s ≫ f = f` and `s(x) = x`, then `s^♯` fixes the image of `R` in `𝒪_{X,x}` |
| `SpecMap_stalkAlgebraMap_comp_residue f x` | `Spec (R → 𝒪_{X,x} → κ(x)) = (Spec κ(x) → X) ≫ f` |
| `residue_stalkAlgebraMap_surjective f hx` | for `f : X ⟶ Spec k` locally of finite type, `k` algebraically closed and `x` closed, the map `k → κ(x)` is surjective |
| `exists_fixed_sub_mem_maximalIdeal f s hs hx hxc a` | in that situation, with `s ≫ f = f` and `s(x) = x`, every `a ∈ 𝒪_{X,x}` is congruent modulo `𝔪_x` to an element fixed by `s^♯` |

`stalkAlgebraMap` is the composite of maps of the scheme structure written out in the Lean
source; it is introduced here to compare `Spec` of it with `f`.

## Identity criterion

Section `Identity`: `X` is an integral scheme with a separated morphism `q : X ⟶ Z`, and `s` is
an endomorphism of `X` with `s ≫ q = q` and `s(x) = x`.

| Declaration | Statement |
|---|---|
| `eq_id_of_fixedPointStalkMap_eq_id q s hs hx h` | if `s^♯ = 𝟙` on `𝒪_{X,x}`, then `s = 𝟙 X` |
| `differenceIdeal_ne_bot q s hs hs1 hx` | if `s ≠ 𝟙 X`, then `I_x ≠ 0` |

## Local rings of a fixed locus

Section `LocalRings`.

| Declaration | Statement |
|---|---|
| `length_self_eq_length_quotient_ker ψ hψ` | for a surjective ring map `ψ : A → B`, the length of `B` over itself is the length of `A ⧸ ker ψ` over `A` |
| `exists_stalkMap_comp_eq_of_isLimit s ι w hι hinj y hx π hπ` | for a presentation `ι` of the fixed locus that is injective on points, a point `y` of `E` and a local homomorphism `π : 𝒪_{Y,ι(y)} → R` to a local ring with `π ∘ s^♯ = π`, `π` factors through the stalk map `𝒪_{Y,ι(y)} → 𝒪_{E,y}` |
| `ker_stalkMap_eq_of_isLimit s ι w hι hinj y hx` | in that situation, the kernel of `𝒪_{Y,ι(y)} → 𝒪_{E,y}` is `I_{ι(y)}` |
| `length_stalk_eq_fixedPointMultiplicity s ι w hι h z` | if `ι` is a closed immersion and `h : Z → E` an open immersion, then the length of `𝒪_{Z,z}` over itself is `fixedPointMultiplicity s (ι (h z))` |

So the local ring of the fixed locus at a point over `x` is `𝒪_{Y,x} ⧸ I_x`, the local ring of
the intersection of the graph of `s` with the diagonal, and its length is the fixed-point
multiplicity.

## Curves

Section `Curve`: `k` is a field and `f : X ⟶ Spec k`.

| Declaration | Statement |
|---|---|
| `eq_genericPoint_of_not_isClosed f hx` | for `f` quasi-compact and smooth of relative dimension `1`, `X` integral, a non-closed point of `X` is its generic point |
| `maximalIdeal_stalk_genericPoint_eq_bot` | the local ring of an integral scheme at its generic point has maximal ideal `0` |
| `fixedPointMultiplicity_ne_top f s hs hs1 hx` | for `f` quasi-compact, separated and smooth of relative dimension `1`, `X` integral, `s ≫ f = f` and `s ≠ 𝟙 X`, the multiplicity at every fixed point is finite |
| `isClosed_of_fixedPointMultiplicity_ne_zero f s hs hs1 hx` | under the same hypotheses, a point of nonzero multiplicity is closed |
| `fixedPointMultiplicity_eq_length f s hs hx hxc t ht` | **uniformizer formula**: for `k` algebraically closed, `f` locally of finite type, `s ≫ f = f`, `x` a closed fixed point and `t` a generator of `𝔪_x`, the multiplicity is the length of `𝒪_{X,x} ⧸ (s^♯ t - t)` |

## Presentations of the fixed locus and finiteness

Section `Over`.

| Declaration | Statement |
|---|---|
| `isClosedImmersion_left_of_isLimit ι w hι` | over a separated `S`-scheme `Y`, the underlying morphism of any equalizer `ι : E → X` of two `S`-morphisms `X ⟶ Y` is a closed immersion |
| `mem_range_iff_fixedPointMultiplicity_ne_zero s ι w hι x` | the image of a presentation of the fixed locus of `s` is the set of `x` with `s(x) = x` and `fixedPointMultiplicity s x ≠ 0` |
| `left_ne_id_of_ne_id hσ` | for `C` over `Spec k`, an endomorphism `σ ≠ 𝟙 C` in `Over (Spec k)` has underlying morphism `≠ 𝟙` |
| `finite_setOf_fixedPointMultiplicity_ne_zero σ hσ` | for `C` proper, smooth of relative dimension `1` and integral over a field `k`, and `σ ≠ 𝟙 C` an endomorphism over `k`, the set of fixed points of nonzero multiplicity is finite |

## Proofs

`fromSpecStalk_comp_eq`: Mathlib's `Scheme.SpecMap_stalkSpecializes_fromSpecStalk` and
`Scheme.SpecMap_stalkMap_fromSpecStalk`. `specMap_comp_fromSpecStalk_injective`: Mathlib's
classification of morphisms from the spectrum of a local ring, `SpecToEquivOfLocalRing`.

`comp_eq_self_iff`: `g` is `Spec ψ` followed by `Spec 𝒪_{X,x} → X`, for the local homomorphism
`ψ = Scheme.stalkClosedPointTo g : 𝒪_{X,x} → K`, and by `fromSpecStalk_comp_eq` the composite
`g ≫ s` is `Spec (ψ ∘ s^♯)` followed by the same map. If `g ≫ s = g`, the point `x` is fixed and
`ψ ∘ s^♯ = ψ` by `specMap_comp_fromSpecStalk_injective`, so `s^♯ a - a ∈ ker ψ ⊆ 𝔪_x`.
Conversely, if every `s^♯ a - a` lies in `𝔪_x`, then `ψ ∘ s^♯ = ψ` because `ψ` is local.

`mem_range_iff_of_isLimit`: if `x = ι(y)`, apply `comp_eq_self_iff` to
`Spec κ(y) → E → Y`, which is fixed by `s` because `ι ≫ s = ι`. Conversely, under the condition
the point `Spec κ(x) → Y` satisfies `g ≫ s = g` by `comp_eq_self_iff`; as a morphism in
`Over S` it lifts through the limit `ι`, and the lift sends the closed point to a preimage of `x`.

`fixedPointMultiplicity_ne_zero_iff`: the length of `𝒪_{X,x} ⧸ I_x` is zero if and only if the
quotient is trivial, that is, `I_x = ⊤`; in a local ring a proper ideal is contained in the
maximal ideal.

`residue_stalkAlgebraMap_surjective`: `x` is closed, so `Spec κ(x) → X` is a closed immersion and
`Spec κ(x) → Spec k` is locally of finite type; `Spec k` is a Jacobson space, so this morphism is
finite, hence `κ(x)` is integral over `k` (`IsFinite.SpecMap_iff`) and `k → κ(x)` is bijective
(`IsAlgClosed.ringHom_bijective_of_isIntegral`). `exists_fixed_sub_mem_maximalIdeal` lifts the
residue class of `a` to a scalar, fixed by `s^♯` by `stalkAlgebraMap_comp_fixedPointStalkMap`.

`eq_id_of_fixedPointStalkMap_eq_id`: by `fromSpecStalk_comp_eq`, `s` and `𝟙` agree after
`Spec 𝒪_{X,x} → X`. Mathlib's `spread_out_unique_of_isGermInjective'` (an integral scheme is germ
injective) gives an open `U ∋ x` on which they agree, and `U` is dense since `X` is irreducible;
two morphisms over a separated `q` that agree on a dense open subscheme of a reduced scheme are
equal (`ext_of_isDominant_of_isSeparated`). `differenceIdeal_ne_bot`: if `I_x = 0`, then
`s^♯ = 𝟙`.

`exists_stalkMap_comp_eq_of_isLimit`: the morphism `g = Spec π ≫ (Spec 𝒪_{Y,ι(y)} → Y)` satisfies
`g ≫ s = g` by `fromSpecStalk_comp_eq`, so as a morphism in `Over S` it lifts to `l` through
`ι`. The lift sends the closed point of `Spec R` to a point mapping to `ι(y)`, which is `y` by
injectivity. The local homomorphism `χ : 𝒪_{E,y} → R` given by `l` at the closed point
(`Scheme.stalkClosedPointTo`) satisfies `Spec (χ ∘ ι^♯) ≫ (Spec 𝒪_{Y,ι(y)} → Y) = l ≫ ι = g`, so
`χ ∘ ι^♯ = π` by `specMap_comp_fromSpecStalk_injective`.

`ker_stalkMap_eq_of_isLimit`: `I = I_{ι(y)}` is contained in `𝔪_{ι(y)}` by
`mem_range_iff_of_isLimit`, so `𝒪_{Y,ι(y)} ⧸ I` is a local ring and the quotient map `π` is local
with `π ∘ s^♯ = π`. By `exists_stalkMap_comp_eq_of_isLimit`, `π` factors through `ι^♯`, so
`ker ι^♯ ⊆ ker π = I`. Conversely `ι^♯ ∘ s^♯ = ι^♯` by `specMap_comp_fromSpecStalk_injective`,
since `ι ≫ s = ι`, so every `s^♯ a - a` lies in `ker ι^♯`.

`length_stalk_eq_fixedPointMultiplicity`: the stalk map of the closed immersion `ι` is
surjective (`Scheme.Hom.stalkMap_surjective`) and the stalk map of the open immersion `h` is an
isomorphism; apply `length_self_eq_length_quotient_ker` to their composite, whose kernel is
`ker ι^♯ = I_{ι(h z)}` by `ker_stalkMap_eq_of_isLimit` (a closed immersion is injective on
points).

`eq_genericPoint_of_not_isClosed`: points of a smooth curve have coheight at most `1`
(`Scheme.coheight_le_one_of_smoothOfRelativeDimension_one`), points of coheight `1` are closed,
and the unique point of coheight `0` of an irreducible quasi-compact scheme is the generic point.
`fixedPointMultiplicity_ne_top`: by `differenceIdeal_ne_bot`, `I_x ≠ 0`. At a closed point the
local ring is a discrete valuation ring, so `I_x = 𝔪_x ^ n` and the length is `n`. At the generic
point the local ring is a field, so `I_x = ⊤` and the multiplicity is `0`.
`isClosed_of_fixedPointMultiplicity_ne_zero`: at the generic point, `I_x ⊆ 𝔪_x = 0` would
contradict `I_x ≠ 0`. `fixedPointMultiplicity_eq_length`: `X` is locally Noetherian, and
`differenceIdeal_eq_span_singleton` of `Langlands.CommutativeAlgebra.DifferenceIdealUniformizer`
applies with `exists_fixed_sub_mem_maximalIdeal`.

`isClosedImmersion_left_of_isLimit`: the uniqueness of limits gives an isomorphism
`e : E ≅ equalizer f g` with `e.hom ≫ equalizer.ι f g = ι`, a commuting triangle of arrows into
`X`. The underlying morphism of Mathlib's `equalizer.ι f g` is a closed immersion by
`isClosedImmersion_equalizer_ι_left`, and `e.hom.left` is an isomorphism of schemes, so
`ι.left = e.hom.left ≫ (equalizer.ι f g).left` is a closed immersion.
`mem_range_iff_fixedPointMultiplicity_ne_zero` combines `mem_range_iff_of_isLimit` with
`fixedPointMultiplicity_ne_zero_iff`. `finite_setOf_fixedPointMultiplicity_ne_zero`: the set is the
image of `equalizer.ι (𝟙 C) σ`, which is closed; its points are closed by
`isClosed_of_fixedPointMultiplicity_ne_zero`; a closed subset of a scheme of finite type over a
field all of whose points are closed is finite (weil-conjectures'
`Scheme.finite_of_isClosed_of_forall_isClosed_singleton`).

The module depends only on `propext`, `Classical.choice` and `Quot.sound`.
