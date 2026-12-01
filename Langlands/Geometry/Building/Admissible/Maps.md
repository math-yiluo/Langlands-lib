# Admissible maps of Bruhat–Tits buildings (KP Definition 14.0.1)

This module defines the `f`-admissible maps of Kaletha–Prasad, Definition 14.0.1, for a
homomorphism `f : G ⟶ H` of affine group schemes over a nonarchimedean local field `F`, with
supplied building data `B : ValuationBuildingData G` and `B' : ValuationBuildingData H`. It
contains definitions and their definitional unfolding lemmas only. It asserts no existence, no
uniqueness and no functoriality: admissible maps depend on choices (KP Lemma 14.0.5 and
Proposition 14.6.2), and the definitions describe one map at a time.

## Translations of the enlarged apartment

KP §4.3.4 makes the enlarged apartment `Ã(S) = A(S) × V(A_G)` an affine space over `V(S)`
through the decomposition `V(S) = V(S') ⊕ V(A_G)`, with `S'` the maximal split torus of
`S ∩ G_der`: `V(S')` translates `A(S)` and `V(A_G)` translates itself.

In the Library the base apartment `B.Apartment` is a torsor under
`TranslationSpace B.i = V(S) ⧸ rootAnnihilator B.i`, and the central factor is
`CentralFactor G`, identified by `CentralFactor.dualEquiv G` with `Hom(X^*_F(G), ℝ)`.
`ValuationBuildingData.enlargedTranslation B : V(S) →ₗ[ℝ] TranslationSpace B.i × CentralFactor G`
has first component the quotient map and second component `v ↦ (χ ↦ ⟨χ|_S, v⟩)`, built from
`BruhatTits.Cartan.restrictionEvaluation B.i`. A vector `v ∈ V(S)` acts on
`B.EnlargedApartment = B.Apartment × CentralFactor G` by `enlargedTranslation B v +ᵥ ·`, using
the product torsor structure. This is the action of KP §4.3.4: a rational character `χ` of `G`
is trivial on `S' ⊂ G_der`, so `⟨χ|_S, v⟩` only sees the `V(A_G)`-component of `v`; and
`rootAnnihilator B.i` is the common kernel of the relative roots, which KP (after Lemma 6.1.6)
identify with `V(A_G)` for connected reductive `G`, so the quotient map only sees the
`V(S')`-component. The Library's `rootAnnihilator` docstring records that this identification is
not made there, and this module does not make it either: the definitions use `V(S)`,
`TranslationSpace B.i` and `CentralFactor G` as they are.

The sign conventions agree with the rest of the Library: by
`KPApartmentData.IsOmegaCompatible.smul_eq_vadd` an element `z` of the centralizer of `S` acts on
`A(S)` by the translation `ν(z)` with `⟨χ, ν(z)⟩ = -ω(χ(z))`, and by
`CentralFactor.smul_apply` it acts on the central factor by `c ↦ c - ω(χ(z))`. Both are the
components of `enlargedTranslation B ν(z)`, as in KP §4.3.4 ("the action of `z ∈ Z(k)` is given
by the translation `ν(z)`"). The definitional lemmas `enlargedTranslation_fst` and
`enlargedTranslation_snd` record the two components.

## Maximal split tori in charts

The apartments of the Library's building are the translates `g · A(S)`, `g ∈ G(F)`, of the base
apartment of the maximal split torus `B.i : S ⟶ G` (`translatedApartmentMap`,
`enlargedTranslatedApartmentMap`); the apartment `g · A(S)` belongs to the maximal split torus
`g S g⁻¹`. Every maximal split torus of `G` has this form (Borel–Tits conjugacy of maximal split
tori), so quantifying over `g ∈ G(F)` quantifies over all maximal split tori of `G` together
with an identification of each with `S`.

`ValuationBuildingData.IsChartTorusMap B B' f g h φ`, for `g ∈ G(F)`, `h ∈ H(F)` and a
homomorphism of tori `φ : S ⟶ S'`, says that the square

`S → G → G → H` (inclusion `B.i`, conjugation by `g`, `f`) equals
`S → S' → H → H` (`φ`, inclusion `B'.i`, conjugation by `h`),

with conjugation the Library's `GroupScheme.innerIso`. Since `B'.i` and the conjugations are
monomorphisms, this says exactly that `f` maps the torus `g S g⁻¹` into the torus `h S' h⁻¹`,
and `φ` is then the resulting map of tori read through the two conjugations. The map
`V(g S g⁻¹) → V(h S' h⁻¹)` induced by `f` is, in these coordinates, the real cocharacter map
`RealTorusSpace.cocharacterMapReal φ : V(S) → V(S')`.

## Admissible maps

KP Definition 14.0.1 (printed p.490): a map `ϕ : B̃(G) → B̃(H)` is `f`-admissible if

1. it is `f`-equivariant: `ϕ(g · y) = f(g) · ϕ(y)` for `g ∈ G(k)`;
2. for every maximal `k`-split torus `S ⊂ G` there is a maximal `k`-split torus `T ⊂ H` with
   `f(S) ⊂ T`, `ϕ(Ã(S, G)) ⊂ Ã(T, H)`, and the resulting map `Ã(S, G) → Ã(T, H)` is
   equivariant for the map `V(S) → V(T)` induced by `f`.

A map `B(G) → B(H)` is `f`-admissible if the analogous conditions hold "with the tildes
removed".

`ValuationBuildingData.IsAdmissibleEnlargedMap B B' f Φ` states this for
`Φ : B.EnlargedBuilding → B'.EnlargedBuilding`, and `ValuationBuildingData.IsAdmissibleMap B B'
f Φ` for `Φ : B.ReducedBuilding → B'.ReducedBuilding`. Each is a structure with two fields:

- `map_smul`: `Φ (g • y) = rationalPoints.map f g • Φ y`;
- `apartment`: for every `g ∈ G(F)` there are `h ∈ H(F)` and `φ : S ⟶ S'` with
  `IsChartTorusMap B B' f g h φ`, and a map `a` of base apartments (enlarged, respectively
  reduced) with `Φ (g · x) = h · a(x)` for every `x` (through `enlargedTranslatedApartmentMap`,
  respectively `translatedApartmentMap`) and
  `a(v + x) = cocharacterMapReal φ v + a(x)` for every `v ∈ V(S)`. The vector `v` acts on the
  enlarged base apartment through `enlargedTranslation` and on the reduced base apartment
  through the quotient map `V(S) → TranslationSpace`.

The map `a` is the source's "resulting map `Ã(S, G) → Ã(T, H)`" read in the charts `g` and `h`.
It is determined by `Φ`: the apartment map of the Library's building data is injective
(`KPApartmentData.apartmentMap_injective`, whose hypotheses are the fields
`ValuationBuildingData.isConnectedReductive` and `ValuationBuildingData.isMaximalSplitTorus`),
hence so are its translates and the enlarged apartment map (`enlargedApartmentMap_injective`).
Stating `a` existentially avoids choosing an inverse of the chart `h`. The source's requirement that the resulting map is affine with linear part
induced by `f` is the equivariance clause: an equivariant map between affine spaces under a
linear map is affine with that linear part.

## The induced map of central factors

`ValuationBuildingData.centralFactorMap f : CentralFactor G →ₗ[ℝ] CentralFactor H` is
precomposition with the pullback of rational characters `characterRestrict f : X^*_F(H) →
X^*_F(G)`, `χ ↦ χ ∘ f`, in the coordinates `CentralFactor G ≃ Hom(X^*_F(G), ℝ)`
(`centralFactorMap_apply`). Under the identification of `V(A_G)` with `Hom(X^*_F(G), ℝ)` by
restriction of characters (KP §4.3, before Definition 4.3.2: `V(A_G) → V(G/G_der)` is bijective)
this is the map `V(A_G) → V(A_H)` induced by `f` whenever `f(A_G) ⊂ A_H`: for a cocharacter `λ`
of `A_G`, `⟨χ, f ∘ λ⟩ = ⟨χ ∘ f, λ⟩`. In general it is the map `V(G/G_der) → V(H/H_der)` induced
by `f`, which is how the proof of KP Proposition 14.1.1 describes the map of central factors.
This is the map appearing in KP Lemma 14.0.5 and Proposition 14.1.1.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
Definition 14.0.1 (printed p.490 / PDF p.521), Lemma 14.0.5 and the map `V(A_G) → V(A_H)`
(printed pp.491–492 / PDF pp.522–523), Proposition 14.1.1 and its proof (printed pp.493–494),
§4.3 before Definition 4.3.2, Definition 4.3.2 and §4.3.4 (printed pp.178–179 / PDF
pp.209–210). The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14 or to §4.3.4. KP (printed p.490) credit the original results on such maps to
Landvogt, *Some functorial properties of the Bruhat–Tits building*, J. reine angew. Math. 518
(2000), 213–241, `landvogt-2000-functorial-properties-bruhat-tits-building`, SHA-256
`881b08bc7b994efe80bd454492634f44185e8f2941c1c37780692a40a330e7eb`; the definitions here follow
KP.
