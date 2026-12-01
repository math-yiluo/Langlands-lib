# Adapted pairs of points (KP Definition 14.5.1 and Remark 14.5.2)

This module defines adapted pairs of points of enlarged buildings, the notion that
Kaletha–Prasad use to classify admissible embeddings `B̃(G) → B̃(H)` for a connected reductive
subgroup `G ⊂ H` (KP §§14.5–14.6). It also defines the loci `B̃(H)_A` and `B(H)_A` of
apartments containing a torus, and the equivariant embeddings of one apartment of KP §14.4.
Everything is stated for supplied building data `B : ValuationBuildingData G` and
`B' : ValuationBuildingData H` over a nonarchimedean local field `F`, a homomorphism
`f : G ⟶ H` (a closed immersion in the source) and a torus `a_G : A ⟶ G` (the split component
`A_G` of `G` in the source). The module contains definitions only; it proves nothing and asserts
no existence. The definitions build on `Langlands.Geometry.Building.Admissible.Maps`
(`IsChartTorusMap`, `enlargedTranslation`).

## Apartment charts

The Library's building `B(G)` consists of the translates `g · A(S)`, `g ∈ G(F)`, of the base
apartment of the maximal split torus `B.i : S ⟶ G`; the apartment `g · A(S)` belongs to the
maximal split torus `g S g⁻¹`, and every maximal split torus of `G` has this form. A maximal split
torus of `G` together with a point of its enlarged apartment is therefore given by a chart: an
element `g ∈ G(F)` and a point `x₀` of the base enlarged apartment `B.EnlargedApartment`, the
point being `g · x₀ = B.enlargedTranslatedApartmentMap g x₀`. The element `n ∈ N_G(S)(F)`
corresponds to `g n g⁻¹ ∈ N_G(g S g⁻¹)(F)`, and `(g n g⁻¹) · (g · x₀) = g · (n · x₀)`.

## Loci of apartments containing a torus

For a torus `j : A ⟶ H`, `enlargedTorusLocus B' j` is the set of points of `B̃(H)` lying in an
enlarged apartment `h · Ã(S')` with `j = ψ ≫ B'.i ≫ (conjugation by h)` for some homomorphism of
tori `ψ : A ⟶ S'`, that is, with `j(A) ⊂ h S' h⁻¹`. `torusLocus B' j` is the same for the
reduced building. For a split torus `A` (in the applications `A_G` and the maximal split tori
`g S g⁻¹` of `G`) this is KP's `B(H)_A`: in §14.4 KP define `B(M)_S` as the union of the
apartments corresponding to maximal split tori that contain `S`, and Definition 14.5.1 uses
`B(H)_{A_G}` in the same way. For a split subtorus `A`, KP §9.3 (before Proposition 9.3.11)
define `B(H_K)_A` as the set of points of the building over the maximal unramified extension `K`
fixed by the maximal bounded subgroup `A(K)_b`; by Proposition 9.3.11(2) it is the union of the
apartments of the maximal `K`-split tori containing `A_K`, and by Proposition 9.3.11(1) its
`Γ`-fixed points are the union of the apartments of the maximal `k`-split tori containing `A`.
The Library definition uses the union of apartments. For a torus that is not split the chart
locus can be empty: for an anisotropic torus `H = A` and `j` the identity, the maximal split
torus of `H` is trivial and contains no image of `A ≠ 1`, while `B(H)` is a point. The rendered
page (printed p.500) writes the index as a subscript, `B(H)_{A_G}`. Since `B̃(H) = B(H) × V(A_H)` and the enlarged apartments are the
products of the reduced ones with `V(A_H)`, the condition `y ∈ B(H)_{A_G}` of Definition 14.5.1 on
the reduced image of `ỹ` is the condition `ỹ ∈ enlargedTorusLocus B' (a_G ≫ f)`.

## Translations in a chart

`enlargedChartTranslate B' h φ y₀ v` is the point `h · (φ_* v + y₀)` of `B̃(H)`, for
`φ : T ⟶ S'` and `v ∈ V(T)`, where `φ_* = RealTorusSpace.cocharacterMapReal φ` and `V(S')` acts on
the enlarged apartment through `enlargedTranslation` (KP §4.3.4). When `f` maps the torus
`g S g⁻¹` into `h S' h⁻¹` through `φ` and `ỹ = h · y₀`, this is the translate `ỹ + v` of KP's
action of `V(S)` on `B̃(H)_S`: by KP Proposition 9.7.2(1) (and its proof through Proposition
9.3.12) there is an action of the split torus's real cocharacter space on the union of the
apartments containing it, whose restriction to each such apartment is the restriction of that
apartment's translation action. (The corrections of 1 November 2024 add, before Proposition
9.3.13, the corresponding argument for the action of `V(S')` on `B(G_K)^Γ_S`, and amend the
statement of Proposition 9.3.12.) So `ỹ + v` does not depend on the apartment `h · Ã(S')` chosen
among those containing `ỹ` and the torus. `chartTranslate` is the same for reduced buildings,
with `V(S')` acting through `V(S') → TranslationSpace B'.i`.

## Adapted pairs

KP Definition 14.5.1 (printed p.500): with `M = Z_H(A_G)`, a pair `(x, y) ∈ B(G) × B(M)` is
adapted if for each maximal split torus `S ⊂ G` with `x ∈ A(S, G)`

1. `y ∈ B(M)_S` and the image `ȳ ∈ B(M)_S / V(S/A_G)` is `N_G(S)(k)`-fixed,
2. `φ_{S, ȳ}(x) = y`, where `φ_{S, ȳ}` is the embedding of Proposition 14.4.1,
3. `G(k)^1_{x+v} ⊂ M(k)^1_{y+v}` for all `v ∈ V(S/A_G)`;

and a pair `(x̃, ỹ) ∈ B̃(G) × B̃(H)` is adapted if `y ∈ B(H)_{A_G}` and `(x, y_M)` is adapted,
where `x` and `y` are the reduced images and `y_M` is the image of `y` in `B(M)` under
`B(H)_{A_G} = B(H)_{A_M} → B(M)`.

`IsAdaptedPair B B' f a_G x̃ ỹ` is the enlarged notion, written directly in terms of `(x̃, ỹ)`
as Remark 14.5.2 indicates. It has two fields:

- `mem_enlargedTorusLocus`: `ỹ ∈ B̃(H)_{A_G}`, kept as its own condition as in the source;
- `isAdaptedChart`: for every chart `(g, x₀)` with `g · x₀ = x̃` there is a chart `(h, y₀)` of
  `H` with `h · y₀ = ỹ` and a map of tori `φ : S ⟶ S'` with `IsAdaptedChart B B' f g x₀ h φ y₀`.

`IsAdaptedChart B B' f g x₀ h φ y₀` collects the conditions for the one torus `g S g⁻¹`, with
`ỹ + v := enlargedChartTranslate B' h φ y₀ v` and `n' := g n g⁻¹` for `n ∈ N_G(S)(F)`:

- `isChartTorusMap`: `f` maps `g S g⁻¹` into `h S' h⁻¹` through `φ`; together with `ỹ = h · y₀`
  this says `ỹ ∈ B̃(H)_{g S g⁻¹}`, the first half of condition (1);
- `normalizer_orbit` (condition (1)): for every `n` there is `u ∈ V(S)` with
  `f(n') · ỹ = ỹ + u`, that is, the image of `ỹ` in `B̃(H)_S / V(S)` is `N_G(S)(F)`-fixed;
- `normalizer_equivariant` (condition (2)): whenever `n · (v + x₀) = w + x₀` in the base enlarged
  apartment, `f(n') · (ỹ + v) = ỹ + w`; that is, the `V(S)`-equivariant map
  `x̃ + v ↦ ỹ + v` from `Ã(S, G)` to `B̃(H)_S` is `N_G(S)(F)`-equivariant (its projection to
  `B(M)` is then the embedding `φ_{S,ȳ}` of Proposition 14.4.1, which maps `x` to `y_M`);
- `stabilizer_le` (condition (3)): `G(F)_{x̃+v} ⊆ f⁻¹(H(F)_{ỹ+v})` for every `v ∈ V(S)`, with
  `enlargedStabilizer`, the full stabilizer of a point of the enlarged building.

### Why these are the source's conditions

Condition (1) is the enlarged form stated in Remark 14.5.2, with one correction to the
displayed comparison. The remark uses an `M(k)`-equivariant isomorphism printed as
`B̃(H)_S / V(S · A_M) → B(M)_S`; the right side must be `B(M)_S / V(S/A_G)`, the set in which
Definition 14.5.1(1) takes the image `ȳ`. (For `G = H = M = SL₂` with diagonal `S` the left
side is the apartment modulo its full translation space, a point, while `B(M)_S` is the
apartment line; the corrections of 1 November 2024 do not amend the remark.) The corrected
comparison follows from §9.7.4: the decomposition (9.7.4), `B̃(H)_M = B(M) × Ã(M, H)` with
`Ã(M, H)` an affine space over `V(A_M)`, is `M(k)`-equivariant, and `B̃(H)_S` corresponds to
`B(M)_S × Ã(M, H)`. Dividing by `V(A_M)` gives `B(M)_S`, on which the image of `V(S)` acts
through `V(S/A_G)`; dividing further by it gives
`B̃(H)_S / V(S · A_M) ≅ B(M)_S / V(S/A_G)`, equivariantly for `N_G(S)(k) ⊂ M(k)`. So condition
(1) of Definition 14.5.1 says that the image of `ỹ` in `B̃(H)_S / V(S · A_M)` is
`N_G(S)(k)`-fixed. The rest of the remark shows, with Corollary 4.3.6, that this is equivalent
to the image of `ỹ` in `B̃(H)_S / V(S)` being `N_G(S)(k)`-fixed: the fibres of
`B̃(H)_S / V(S) → B̃(H)_S / V(S · A_M)` are torsors under `V(A_M/A_G)`, the bounded group
`N_G(S)(k)/S(k)` has a fixed point in an invariant fibre, and its action commutes with
`V(A_M/A_G)`. The field `normalizer_orbit` is this last form.

Condition (3) is the enlarged form stated in Remark 14.5.2, `G(k)_{x̃+v} ⊂ H(k)_{ỹ+v}` for all
`v ∈ V(S)`, which the remark derives from Corollary 9.7.3 and Lemma 4.3.3. The Library's
`enlargedStabilizer` is the full stabilizer for the product action on `B̃(G)`, which equals
`G(F)^1 ∩ G(F)_x = compactStabilizer` at the reduced image (`enlargedStabilizer_eq_compactStabilizer`,
Lemma 4.3.3). The inclusion is required at every translate `x̃ + v`.

Remark 14.5.2 does not restate condition (2). The form used here is derived as follows.
Proposition 14.4.1(1) says that a `V(S) ⋊ N_G(S)(k)`-equivariant embedding of the apartment is
determined by its image, a `V(S)`-orbit fixed by `N_G(S)(k)`, and `φ_{S,ȳ}` is the embedding with
image the orbit of `y`. The map `x + v ↦ y + v` is `V(S)`-equivariant with that image. So
`φ_{S,ȳ}(x) = y` holds exactly when this map is `φ_{S,ȳ}`, that is, when it is also
`N_G(S)(k)`-equivariant. In enlarged coordinates, the decomposition `B̃(H)_M = B(M) × Ã(M, H)`
of §9.7.4 is `M(k)`-equivariant, and `G(k) ⊂ M(k)` acts on the factor `Ã(M, H)` and on `V(A_G)`
through the valuation homomorphisms, which are compatible with `V(A_G) → V(A_M)`
(functoriality, Lemma 2.6.16, used in the proof of Lemma 14.3.2). So the second coordinates
of the enlarged map `x̃ + v ↦ ỹ + v` are equivariant automatically, and its
`N_G(S)(k)`-equivariance is equivalent to that of the reduced map `x + v ↦ y_M + v`. The field
`normalizer_equivariant` states this equivariance for the translates `x̃ + v`. Given it, the
field `normalizer_orbit` follows (take `v = 0` and `w` with `n · x₀ = w + x₀`); it is kept as its
own field so that the definition contains all three of the source's conditions.

The source quantifies over every maximal split torus `S` with `x ∈ A(S, G)`, and so does
`isAdaptedChart`, over every chart `(g, x₀)` of `x̃`. Lemma 14.5.3 shows that one torus
suffices; that lemma is not used in the definition. For each chart of `x̃` the conditions are
checked in one apartment of `H` containing `ỹ` and the torus. By the chart-independence of the
translation action recalled above, they do not depend on that apartment.

## Equivariant embeddings of an apartment

KP §14.4 (printed p.498) considers embeddings `φ : A(S, G) → B(M)_S` that are
`V(S/A_G) ⋊ N_G(S)(k)`-equivariant: there is a maximal split torus `T ⊂ M` containing `S` with
`φ(A(S, G)) ⊂ A(T, M)`, the resulting map is affine with linear part `V(S/A_G) → V(T/A_M)`, and
`φ` commutes with `N_G(S)(k)`. `IsNormalizerApartmentEmbedding B B' f Φ` states this for
`Φ : B.Apartment → B'.ReducedBuilding`, with `B'` the data of `M` and `f : G ⟶ M`, in the
source's setting a closed immersion with `A_G ⊂ A_M`. Its fields:

- `apartment`: there are `h ∈ H(F)` and `φ : S ⟶ S'` with `IsChartTorusMap B B' f 1 h φ` (the
  torus `S` maps into `h S' h⁻¹`) and a map `a : A(S) → A(S')` with `Φ = h · a` and
  `a(v + z) = φ_* v + a(z)` for `v ∈ V(S)`, where `V(S)` acts through the quotient maps to the
  translation spaces;
- `map_smul`: `Φ(n · z) = f(n) · Φ(z)` for `n ∈ N_G(S)(F)`;
- `injective`: `Φ` is injective.

In the source's setting injectivity follows from the first field, because the linear part
`V(S/A_G) → V(T/A_M)` is injective (`(S ∩ A_M)° = A_G`, KP §14.4). For an arbitrary
homomorphism `f` the first two fields alone would also allow constant maps (for instance for
trivial `f`), so the predicate requires injectivity explicitly.

The source's `V(S/A_G)` acts through `V(S) → V(S/A_G)`; the image of `V(A_G)` in `V(T)` lies in
`V(A_M)`, which acts trivially on `A(T, M)`. The embedding is stated for the base apartment
`A(S)`; for the apartment `g · A(S)` of `g S g⁻¹` the corresponding embedding is
`z ↦ f(g) · Φ(z)` in the chart `g`, which is the transport of structure of Proposition
14.4.1(2).

## Scope

These are predicates on points and maps. The module does not assert that adapted pairs exist
(KP §14.8), that they determine admissible embeddings (Proposition 14.6.1), or any
independence of choices. The equivalences recalled above between the source's reduced
conditions and the enlarged ones are explanations of the definition; the module does not prove
them.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Definition 14.5.1, Remark 14.5.2 and Lemma 14.5.3 (printed p.500 / PDF p.531); §14.4 and
Proposition 14.4.1 (printed pp.497–499 / PDF pp.528–530); Lemma 14.3.2 and its proof (printed
pp.496–497); Proposition 9.3.11 and Proposition 9.3.12 (printed p.337 / PDF p.368);
Proposition 9.7.2, Corollary 9.7.3 and §§9.7.4–9.7.5 (printed pp.369–372 / PDF pp.400–403);
Lemma 4.3.3 and §4.3.4 (printed p.179 / PDF p.210). The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, PDF pp.39–40, amend the
proof of Proposition 9.3.11 (references only), the statement of Proposition 9.3.12 (the bounded
set lies in an apartment; the superscripts `Γ` are deleted) and add, before Proposition 9.3.13,
the construction of the translation action on `B(G_K)^Γ_S`. They list no change to Chapter 14,
§9.7 or §4.3.
