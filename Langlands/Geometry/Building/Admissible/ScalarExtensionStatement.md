# Extension of scalars over the maximal unramified extension (KP 7.9.2, Galois case)

This module states `Langlands.Geometry.Building.GaloisScalarExtensionStatement`: over the maximal
unramified extension `K` of a nonarchimedean local field, the embedding `B(G) → B(G_ℓ)` of KP
7.9.2 along a finite Galois extension `ℓ/K` splitting a maximal torus exists, is unique among
the maps satisfying `IsGaloisScalarExtension`, and is injective. It states the result and does
not prove it.

## Statement

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its maximal unramified
extension with the normalized valuation `v = MaximalUnramified.valuation F`, `G` a `K`-group
scheme with building data `B : MaximalUnramified.BuildingData F G` (so `G` is connected
reductive, `B.i : S → G` is a maximal split torus and `B(G) = B.ReducedBuilding`), and
`t : T → G` a maximal torus (`IsMaximalTorus t`) with `s : S → T` such that `s ≫ t = B.i`.
Let `ℓ/K` be a finite Galois extension, `vℓ` a surjective integer-valued valuation of `ℓ`, and
`e` a natural number with `vℓ(a) = v(a)^e` for all `a ∈ K`. Since `K` is Henselian, being
algebraic over the complete field `F`, `vℓ` is then the normalization of the unique extension of
`v` and `e` is the ramification index, which is the setting of KP §7.9. Assume that the base change
`t_ℓ : T_ℓ → G_ℓ` is a maximal split torus of `G_ℓ = baseChanged K ℓ G`, that is, `ℓ` splits
`T`, and let `D` be an apartment class of `(G_ℓ, T_ℓ)` for the order function of `vℓ`
(`KPApartmentData t_ℓ (order vℓ)`; `D.ReducedBuilding` is the reduced building of `G_ℓ`). Then:

1. there is exactly one map `θ : B(G) → D.ReducedBuilding` with
   `IsGaloisScalarExtension ℓ vℓ t B s D e θ`, that is, `θ` is `G(K)`-equivariant for
   `G(K) → G_ℓ(ℓ)` (`rationalExtend`) and maps `A(S)` to `Gal(ℓ/K)`-fixed points of
   `A(T_ℓ)` by an affine map. The apartments are those of the reduced buildings: `A(S)` and
   `A(T_ℓ)` are affine spaces over the translation spaces `V(S)/rootAnnihilator(B.i)` and
   `V(T_ℓ)/rootAnnihilator(t_ℓ)`, the quotients by the directions annihilated by all roots. The
   linear part of the affine map is the map induced on these quotients by
   `e • scalarExtensionDirection ℓ s`, where `scalarExtensionDirection ℓ s : V(S) → V(T_ℓ)` is
   induced by `s` and base change of cocharacters;
2. every such `θ` is injective.

## Relation to the source

KP 7.9.2 (printed p.275) treats a quasi-split connected reductive group `G` over a field with a
Henselian discrete valuation and a finite field extension `ℓ`; this statement treats the
finite Galois extensions `ℓ/K` that split `T`. KP choose a maximal torus
`T` containing the maximal split torus `S` (the centralizer of `S`), identifies the point of
`A(S)` given by the Chevalley valuation of a `K`-pinning with the corresponding point of
`A(T_ℓ)`, extends this affinely with linear part `V(S) → V(T_ℓ)`, and extends the result
`G(K)`-equivariantly to an embedding `B(G) → B(G_ℓ)`, using KP Proposition 7.6.3. KP show
there that the result does not depend on the pinning (Proposition 6.1.22) nor on the torus (all
choices are `G(K)`-conjugate). Over `K = F^ur`, a field of dimension at most one, every connected
reductive group is quasi-split (Steinberg's theorem, KP Theorem 2.3.3(2)), so `G` here is
quasi-split; a maximal torus containing `S` is then the centralizer of `S`.

The statement differs from the source in four respects.

- **Galois extensions only.** The map is characterized by `IsGaloisScalarExtension`, which uses
  the action of `Gal(ℓ/K)` on `A(T_ℓ)`; KP 7.9.2 also covers non-Galois finite extensions,
  which this statement does not treat. For `ℓ/K` Galois, KP state that the image
  of `A(S)` is the set of `Gal(ℓ/K)`-fixed points of `A(T_ℓ)`; the statement uses only that the
  image consists of fixed points.
- **Normalized valuations.** KP use on `ℓ` the extension of the valuation of `K`, with values in
  `(1/e)ℤ`; the Library's apartments over `ℓ` use the normalized valuation `vℓ`, which is `e`
  times that extension. Rescaling identifies the two apartments of `T_ℓ` by multiplication by
  `e`, which is why the linear part of the apartment map is induced by `e` times the natural
  map.
- **Reduced buildings.** The statement concerns the reduced buildings `B(G)` and `B(G_ℓ)`, as
  does KP 7.9.2. Following KP §6.1(c) and Definition 6.1.27, in the form given by the authors'
  corrections (valuations of the root datum of `(G_ad, S_ad)`), the reduced apartment `A(S)` is an
  affine space over `V(S)` modulo the directions annihilated by all roots; the Library realizes
  this quotient as `V(S)/rootAnnihilator(B.i)`, and likewise for `T_ℓ`. The map
  `scalarExtensionDirection ℓ s` is defined on the unreduced spaces, and only the map it induces
  on the quotients enters the statement.
- **Uniqueness.** KP construct the map; here it is characterized as the unique map with the
  three properties of `IsGaloisScalarExtension`. The page
  `Langlands/Geometry/Building/Admissible/ScalarExtension.md` explains why the properties
  determine the map and why the Galois condition is needed for that. Injectivity is part of
  KP's statement that 7.9.2 gives an embedding.

The hypothesis `IsMaximalTorus t` together with `s ≫ t = B.i` says that `T` is a maximal torus
of `G` containing `S`; that `t_ℓ` is a maximal split torus of `G_ℓ` says that `ℓ` splits `T`.
For a split maximal torus the apartment class `D` is unique
(`KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus`), so quantifying over `D` loses
nothing.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §7.9.2 and Remark 7.9.3
(printed p.275 / PDF p.306), Propositions 6.1.22 and 7.6.3, Theorem 2.3.3(2) (printed p.79 /
PDF p.110), §6.1(c) and Definition 6.1.27 (printed pp.209–210). The authors' corrections of
1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to §7.9;
on PDF p.32 they replace the third paragraph of §6.1(c) and Definition 6.1.27 by the version using
`(G_ad, S_ad)`.
