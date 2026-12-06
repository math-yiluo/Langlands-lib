# Extension of scalars along a finite Galois extension (KP 7.9.2)

KP §7.9 work over a Henselian field `k` with a discrete valuation, which they allow to be
non-normalized, and on a finite extension `ℓ` of `k` they use the unique extension of that
valuation, without renormalizing it. This module works with integer-valued valuations, and the
setting it is designed for is the following. `k` is Henselian with normalized discrete valuation
`v` (normalizing `v` is this module's convention). `G` is a quasi-split connected reductive
`k`-group with maximal split torus `S`, and `T ⊇ S` is a maximal torus of `G` (for quasi-split
`G`, the centralizer of `S`). `ℓ/k` is a finite Galois extension splitting `T`, `vℓ` is the
normalization of the unique extension of `v` to `ℓ`, and `e` is the ramification index of `ℓ/k`.
In this setting KP 7.9.2 constructs a natural embedding `B(G) → B(G_ℓ)` of reduced buildings, and
the predicate `IsGaloisScalarExtension` of this module characterizes it. The module also defines
a predicate on metrics on a reduced building, used for closest points in KP §14.8. It contains
definitions only; it proves nothing.

The building data `B : IntegerValuationBuildingData v G` bundle part of the setting: that `G` is
connected reductive, that `S` (with inclusion `B.i`) is a maximal split torus of `G`, the
apartment class of `S` for the order function of `v`, the centralizer `Z_G(S)` and the
compatibility of that class with `Z_G(S)(k)` (axiom V 6 of KP Definition 6.1.2). The remaining
data are separate parameters, and the definitions impose none of the remaining conditions of the
setting on them: the field `k` with its integer-valued valuation `v` (neither Henselian nor
normalized is required), an arbitrary field `ℓ` with a `k`-algebra structure (neither finite nor
Galois is required) and an integer-valued valuation `vℓ`, a torus `T` with a map to `G`, a
natural number `e` and an apartment class `D` of `T_ℓ` for the order function of `vℓ`. In
particular the fixedness condition below quantifies over all `k`-algebra automorphisms of `ℓ`.
Outside the setting the predicate need not describe a natural map and can be unsatisfiable (see
the last two paragraphs of "Relation to KP 7.9.2").

## Definitions

- `scalarExtensionDirection ℓ s : V(S) → V(T_ℓ)` for `s : S → T`: the real-linear map induced
  by `s` (`cocharacterMapReal s`) followed by base change of cocharacters
  `X_*(T) → X_*(T_ℓ)` (`cocharacterLattice.baseChange`), where `T_ℓ = T ×_k ℓ` is the base
  change of `T` along `k → ℓ` (`CommGroupScheme.baseChange (algebraBaseMap k ℓ)`).

- `IsGaloisScalarExtension ℓ vℓ t B s D e θ`, for a torus `t : T → G`, `s : B.S → T`, an
  apartment class `D : KPApartmentData t_ℓ (order vℓ)` of the base-changed torus
  `t_ℓ : T_ℓ → G_ℓ` (`G_ℓ = baseChanged k ℓ G`) for the order function of `vℓ`, a natural number
  `e` and a map `θ : B(G) → B(G_ℓ)` of reduced buildings (`D.ReducedBuilding` is the reduced
  building of `G_ℓ` built from `D`). It is the conjunction of:
  1. `comp_eq`: `s ≫ t` is the inclusion `B.i` of `S` into `G`, that is, `T` contains `S`
     through `s`;
  2. `equivariant`: `θ(g · y) = g · θ(y)` for `g ∈ G(k)`, where `G(k)` acts on `B(G_ℓ)` through
     `G(k) → G_ℓ(ℓ)` (`rationalExtend k ℓ G`);
  3. `apartment`: there is `α : A(S) → A(T_ℓ)` with `θ(apartmentMap x) = apartmentMap (α x)`,
     `α(w + x) = e · scalarExtensionDirection ℓ s w + α(x)` for `w ∈ V(S)` (translations taken
     in the translation spaces `V(S)/V(S)_0` and `V(T_ℓ)/V(T_ℓ)_0` of the reduced apartments,
     `V_0` the common kernel of the roots), and every value `α(x)` fixed by every
     `k`-algebra automorphism `σ` of `ℓ` under the Library's action
     `RootFunctionFamily.galoisAction` on root function families of `(T_ℓ, G_ℓ)`. When `ℓ/k`
     is Galois these automorphisms form `Gal(ℓ/k)`. The condition asks that each image point be
     fixed; it does not ask that the image of `A(S)` be all of the fixed points.

  In KP's setting `T_ℓ` is a split maximal torus of `G_ℓ`, and `vℓ(a) = v(a)^e` for `a ∈ k`.
  For a split maximal torus the apartment class `D` is unique
  (`KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus`).

- `KPApartmentData.IsRootDistanceMetric D m`: for a metric `m` on `D.ReducedBuilding`, every
  translated apartment chart `x ↦ g · apartmentMap x` of `A(S)` is an isometry from the root
  distance `D.rootDistance x y = (∑ₐ a(x − y)²)^{1/2}` (sum over the relative roots,
  `KPApartmentData.rootDistance`).

## Relation to KP 7.9.2

Throughout this section, except its last three paragraphs, `k`, `v`, `G`, `S`, `T`, `ℓ`, `vℓ`
and `e` are as in the setting described at the top; in particular `ℓ/k` is finite Galois. KP fix a maximally split maximal torus `T` (here: `T ⊇ S` with
`V(T) = V(S)` in KP's notation, `V(T)` being built from the `k`-rational cocharacters), use on
`ℓ` the unique extension `ω` of the valuation of `k` (not normalized), and define
`A(S) → A(T_ℓ)` as the affine map with linear part the natural map `V(T) → V(T_ℓ)` sending the
point `o` of a `k`-pinning to the point `o_ℓ` of the same pinning viewed over `ℓ`. It does not
depend on the pinning (KP Proposition 6.1.22), and it extends to `B(G) → B(G_ℓ)` equivariantly
(KP Proposition 7.6.3). When `ℓ/k` is Galois, KP state that the image of `A(S)` is the set of
`Gal(ℓ/k)`-fixed points of `A(T_ℓ)`. The predicate only asks that every image point be fixed. In
this setting the two agree for a map satisfying the predicate: the fixed points of `A(T_ℓ)` form
an affine subspace whose direction is the space of `Gal(ℓ/k)`-fixed vectors of the reduced
translation space of `A(T_ℓ)`; averaging over the finite group `Gal(ℓ/k)` shows that this space is
the image of the reduced translation space of `A(S)`, so an affine map with linear part induced by
`e · scalarExtensionDirection ℓ s`, `e > 0`, and fixed values fills it.

`IntegerValuation.order` accepts any integer-valued valuation; the factor `e` comes from the
normalization of the input valuations. When `v` and `vℓ` are normalized as above, the additive
order `order vℓ` on `ℓ^×` is `e · ω`, `e` times the extension `ω` of `order v`. Rescaling the
valuations of the root datum by `e` identifies `A_ω(T_ℓ)` with `A_{vℓ}(T_ℓ)` by
`o + w ↦ e·o + e·w`, which is why the linear part in `apartment` is `e` times the natural map.
Since the extension of `v` is unique, `vℓ ∘ σ = vℓ` for every `σ ∈ Gal(ℓ/k)`. The Galois action
on valuations of the root datum of `(G_ℓ, T_ℓ)` is KP's "obvious action"
`φ ↦ ((a, u) ↦ φ(σ⁻¹ a, σ⁻¹ u))`, which is `RootFunctionFamily.galoisAction`.

So in this setting the embedding of KP 7.9.2 satisfies `IsGaloisScalarExtension`. Conversely,
in that setting the three conditions determine `θ`. Two such maps differ on `A(S)` by a
translation by a `Gal(ℓ/k)`-fixed vector of the translation space of `A(T_ℓ)`. Such a vector
lies in the image of `V(S)`, because the Galois fixed vectors of `V(T_ℓ)` are the image of
`V(S)`. Since the KP embedding is injective and `G(k)`-equivariant,
`G(k)_x = G(k) ∩ G_ℓ(ℓ)_{θ(x)}`. So the second map would give `G(k)_x ⊆ G(k)_{x + w}` for all
`x ∈ A(S)` and a fixed `w ∈ V(S)`, which forces `w ∈ V(S)_0`.

The fixedness condition cannot be dropped: `G(k)`-equivariance together with the affine form on
`A(S)` does not determine `θ` in general. An example is the quasi-split special unitary group
in three variables attached to a wildly ramified quadratic extension (`p = 2`): there `V(T_ℓ)`
contains `N(k)`-fixed vectors outside the image of `V(S)` whose small translates keep all the
stabilizer inclusions.

The characterization above is stated for finite Galois extensions `ℓ/k`, as is KP's description
of the image. The predicate accepts any field `ℓ` with a `k`-algebra structure, and for a
non-Galois finite extension the `k`-algebra automorphisms of `ℓ` can be too few for the image of
`A(S)` to be the fixed apartment. For example, let `k = ℚ₂`, let `E = k(ζ₃)` be its unramified
quadratic extension, and let `ℓ = E(π)` with `π³ = 2ζ₃` (Eisenstein over `E`, so `e = 3`). An
automorphism of `ℓ/k` moving `ζ₃` would make `σ(π)/π` a unit whose cube is `ζ₃`, which is
impossible in the residue field `𝔽₄`, where every nonzero cube is `1`; so every `k`-algebra
automorphism of `ℓ` fixes `E`. For `G = Res_{E/k} SL₂` with diagonal torus `T = Res_{E/k} 𝔾ₘ`,
these automorphisms fix every point of the rank-two apartment `A(T_ℓ)`, while the map of KP
7.9.2 satisfies the predicate with `e = 3` and has a one-dimensional image. KP 7.9.2 itself also
covers non-Galois finite extensions; this module does not characterize the map there.

The Henselian hypothesis cannot be dropped either, even when `vℓ` restricts to `v^e`: for a
valuation `vℓ` that is moved by `Gal(ℓ/k)` the Galois-fixed condition can fail at every point.
Take `k = ℚ` with the `5`-adic valuation, `ℓ = ℚ(i)` with the normalized valuation at the prime
`2 + i` (so `e = 1`), and `G = SL₂` with its diagonal torus `T = S`. For every point `φ` of
`A(T_ℓ)` and the positive root `a`, compatibility with `diag(z, z⁻¹)` gives
`φ_a(x_a(z²)) = φ_a(x_a(1)) + 2·ord_ℓ(z)`. At `z = 2 + i` and its conjugate `2 − i` the orders
are `1` and `0`, so complex conjugation moves every point of `A(T_ℓ)`, and no map satisfies
`IsGaloisScalarExtension`.

The root-distance condition fixes one choice of the metric KP use in §14.8, where they take a
closest point in the embedded building. KP's metric on the reduced building comes from a
compatible system of Weyl-group-invariant Euclidean metrics on the reduced apartments (KP §1.1,
§4.2); on the enlarged building it is complemented by an independent Euclidean metric on
`V(A_G)` (KP §4.3.5). The predicate concerns the reduced factor only and takes the inner product
`∑ₐ a(·)a(·)` over the roots. It is Weyl-group-invariant, since the Weyl group permutes the
roots, and positive definite on the reduced translation space, since the roots separate its
directions. Since any two points of the building lie in a common apartment, such a metric is
determined by its restriction to apartments.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: the opening of §7.9
(printed p.273 / PDF p.304), §7.9.2 and Remark 7.9.3 (printed p.275 / PDF p.306), Proposition
7.6.3, Proposition 6.1.22, Definition 6.1.2, §4.2 (printed p.168 ff.), §4.3.5 (printed
pp.179–180 / PDF pp.210–211), §14.8 before Lemma 14.8.3 (printed p.507 / PDF p.538). The authors'
corrections of 1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to §7.9 or
§14.8.

`scalarExtensionDirection_tmul` computes the direction map on pure tensors by composing the cocharacter with the torus map and extending scalars.
