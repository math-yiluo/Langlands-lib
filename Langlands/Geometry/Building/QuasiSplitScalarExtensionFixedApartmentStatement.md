# The image of the apartment under a finite Galois scalar extension

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
§7.9.2, printed p. 275 (PDF p. 306), last sentence of the first paragraph,
and Remark 7.9.3 on the same page. The 1 November 2024 corrections,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave §7.9.2 unchanged.

## The statement

`QuasiSplitScalarExtensionFixedApartmentStatement` quantifies over:

- a field `k` with a surjective integer valuation `v` (`hv`) whose
  valuation ring is Henselian (`hH`), and a finite Galois extension
  `ℓ/k`;
- a smooth affine group scheme `G` over `k`, locally of finite type, and
  building data `B : IntegerValuationBuildingData v G` with maximal split
  torus `B.S`;
- a finite Galois extension `K/k` containing `ℓ` (`IsScalarTower k ℓ K`,
  with `K/ℓ` finite Galois), and a Galois-compatible pinning
  `P : GaloisCompatiblePinningData k K G` whose descended torus `T`
  represents the centralizer of `B.S` (`hj`) and is a closed subgroup
  (`hjc`);
- building data `C : IntegerValuationBuildingData
  (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G)` for the
  integer-normalized valuation of `ℓ`, and a largest split subtorus `a`
  of the base change `T_ℓ = T ×ₖ ℓ` (`ha`) that is the maximal split
  torus `S_ℓ = C.S` of `C` (`hCa : a ≫ (inclusion of P)_ℓ = C.i`);
- a point `y : C.Apartment` of the apartment of `S_ℓ`.

Let `θ` be the embedding of
`quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa`, a map
from `B.ReducedBuilding` to `C.ReducedBuilding`. The statement asserts
that the following are equivalent:

1. `θ (B.apartmentMap x) = C.apartmentMap y` for some `x : B.Apartment`,
   that is, `y` lies in the image of the apartment of `B.S`;
2. for every `σ : ℓ ≃ₐ[k] ℓ`, every character `c` of `T_ℓ`, every natural
   number `n > 0` and all characters `b, b'` of `S_ℓ` with
   `characterLattice.comapHom a c = n • b` and
   `characterLattice.comapHom a (characterLattice.galoisRepresentation k ℓ T σ c) = n • b'`,
   and for every `g` in `G(ℓ)`,

   `y.val b' (rationalConjugate k ℓ G σ g) = y.val b g`.

Condition 2 says that `y` is fixed by `Gal(ℓ/k)`, as explained in the
next section.

The typeclass assumptions `[Smooth G.X.hom]` and
`[LocallyOfFiniteType G.X.hom]` are those of
`quasiSplitFiniteSeparableExtension`. For building data they hold
automatically, because `B.isConnectedReductive` contains smoothness of
`G`. The instances `FiniteDimensional ℓ K` and `IsGalois ℓ K` hold in any
tower `k ⊆ ℓ ⊆ K` with `K/k` finite Galois.

## The Galois action on the apartment of `S_ℓ`

A point `y` of `C.Apartment` is a valuation of the root datum, recorded
as a root-function family: `y.val b g ∈ ℝ ∪ {∞}` for a character `b` of
`S_ℓ` and `g ∈ G(ℓ)`, with `y.val b g = ∞` when `b` is not a root of
`S_ℓ` or `g ∉ U_b(ℓ)` (`IsRootDatumValuation`). The group
`Gal(ℓ/k)` acts on `G(ℓ)` by `rationalConjugate`. The torus `T` is
defined over `k`, so `Gal(ℓ/k)` also acts on the characters of `T_ℓ` by
`characterLattice.galoisRepresentation`, which on points is
`(σ c)(t) = σ (c (σ⁻¹ t))`. For `σ ∈ Gal(ℓ/k)` the semilinear image
`σ(S_ℓ)` is again a split subtorus of `T_ℓ`, so it equals the largest one
`S_ℓ`, and `σ` induces an automorphism `b ↦ σ b` of the character
lattice of `S_ℓ` that is compatible with restriction from `T_ℓ` and
permutes the roots. KP's "obvious action" of `Gal(ℓ/k)` on valuations of
the root datum of `G_ℓ` is `(σ y)_{σ b}(σ g) = y_b(g)`, and `y` is fixed by
`σ` exactly when `y_{σ b}(σ g) = y_b(g)` for all `b` and `g`. This is
the convention of `RootFunctionFamily.galoisAction` in the module
`RootFunctionGaloisAction`, which treats base changes of tori defined
over `k`. The torus `S_ℓ` is in general not such a base change, so the
statement writes the condition out.

The statement does not refer to the automorphism `b ↦ σ b` of the
character lattice of `S_ℓ`; it describes it by restriction from `T_ℓ`.
Restriction `X^*(T_ℓ) → X^*(S_ℓ)` of characters defined over `ℓ` has
finite cokernel but need not be surjective, and it can miss every root.
For example, let `K/k` be biquadratic, `ℓ` an intermediate quadratic
field, and `G = R_{K/k} PGL₂`. Then `K ⊗_k ℓ ≅ K × K`, so `G_ℓ` is isomorphic to
`R_{K/ℓ} PGL₂ × R_{K/ℓ} PGL₂`, `S_ℓ` has rank two with roots `±b₁, ±b₂`, and the
characters of `T_ℓ` defined over `ℓ` restrict to the even multiples
`2m₁ b₁ + 2m₂ b₂`, none of which is a root. A condition tested only on
restrictions of characters of `T_ℓ` would then be empty. In condition 2
every character `b` of `S_ℓ` is reached through a positive multiple: some
`n • b` is the restriction of a character `c`, and then the restriction
of `σ c` is `σ(n • b) = n • σ b`. Because the character lattice of `S_ℓ`
is torsion-free, `n • b' = n • σ b` forces `b' = σ b`. So condition 2 is
exactly `y_{σ b}(σ g) = y_b(g)` for all `σ`, `b` and `g`.

## Relation to the source

In §7.9.2 the source considers a connected reductive quasi-split `G`, a
maximally split maximal torus `T`, and a finite extension `ℓ/k`, and
defines an injection of the apartment `A` of `T` into the apartment
`A(T_ℓ)`; the apartment of `T_ℓ` is the apartment of its maximal split
subtorus `S_ℓ`. When `ℓ/k` is Galois, the image of `V(T) → V(T_ℓ)` is
`V(T_ℓ)^{Gal(ℓ/k)}`, the Galois group acts on the valuations of the
relative root datum of `G_ℓ` with respect to `T_ℓ` preserving `A(T_ℓ)`,
and the source states that the image of `A` in `A(T_ℓ)` equals
`A(T_ℓ)^{Gal(ℓ/k)}`. That is the present statement, for the injection
underlying `quasiSplitFiniteSeparableExtension`.

The source measures both apartments with one valuation, the unique
extension of the valuation of `k` to `ℓ`, while `C` uses the
integer-normalized valuation of `ℓ`, which multiplies distances over `ℓ`
by the ramification index `e(ℓ/k)`. Fixed points and the image of the
apartment are unchanged by this rescaling.

Remark 7.9.3 of the source notes that at the level of buildings the image
of `B(G)` is contained in the `Gal(ℓ/k)`-fixed points of `B(G_ℓ)` and can
be strictly smaller, already for `SL₂` over `ℚ₂`. The statement concerns
only apartments, where equality holds.

## Proof outline

The module `QuasiSplitFiniteSeparableExtension` proves that `θ` sends the
Chevalley point of `P` to the Chevalley point `o_ℓ` of the restricted
pinning `P.baseChangeTower ℓ`
(`quasiSplitFiniteSeparableExtension_chevalleyPoint`), and that `θ` is
affine on the apartment of `B.S`, with linear part `e(ℓ/k)` times the
natural cocharacter map `V(S) → V(S_ℓ)`
(`quasiSplitFiniteSeparableExtension_apartmentMap_vadd`). The point
`o_ℓ` comes from a pinning defined over `k`, so it is fixed by
`Gal(ℓ/k)`; the image of `V(S)` consists of `Gal(ℓ/k)`-fixed vectors; and
non-root values are `∞` on both sides. This gives 1 ⇒ 2. Conversely, if
`y = w + o_ℓ` satisfies 2, then `b(σ⁻¹ w − w) = 0` for every root `b`, so
the class of `w` in the translation space `V(S_ℓ)/V(S_ℓ)^Φ` of the
apartment is fixed by the finite group `Gal(ℓ/k)`. Averaging over the
group replaces `w` by a fixed vector of `V(S_ℓ)` with the same class, and
the fixed vectors are the image of `V(S)`. Dividing by `e(ℓ/k)` gives a
point `x` of the apartment of `B.S` with `θ (B.apartmentMap x) =
C.apartmentMap y`.

This module states the result and does not prove it.
