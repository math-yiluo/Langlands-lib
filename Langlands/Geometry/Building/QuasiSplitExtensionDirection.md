# The translation direction through the extended centralizer torus

Kaletha and Prasad construct the extension of scalars `B(G) → B(G_ℓ)` for a
quasi-split group in *Bruhat–Tits Theory: A New Approach* (2023), §7.9.2,
printed p. 275 (PDF p. 306). There `T` is a maximally split maximal torus of
`G`, and the linear part of the apartment map is the natural embedding
`V(T) → V(T_ℓ)`. In KP's notation `V(T)` is the real span of the `k`-rational
cocharacters of `T`, that is `V(S)` for the maximal split subtorus `S` of `T`.
Likewise `V(T_ℓ)` is `V(S_ℓ)` for the maximal `ℓ`-split subtorus `S_ℓ` of
`T_ℓ`. The retained source is `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The reduced translation spaces, quotients by the common kernel of the roots,
follow corrected §6.1(c), p. 32 of `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.

## The split part of the extended torus

The setting is a field extension `ℓ/k` and a group scheme `G` over `k` that is
affine and locally of finite type. It contains a homomorphism `i : S → G`
from a commutative group scheme and a closed subgroup `t : T → G` from a
commutative group scheme representing the centralizer of `i`, that is,
`(torusCentralizer i).IsRepresentedBy t`. Base change along `k → ℓ` is
written `S_ℓ`, `T_ℓ`, `G_ℓ`, `i_ℓ` and `t_ℓ`.

The structure `QuasiSplitExtensionTorus t` records:

- a commutative group scheme `splitPart` over `ℓ` with a homomorphism
  `inclusion` to `T_ℓ`, which is a largest split subtorus of `T_ℓ`
  (`IsLargestSplitSubtorus`: a closed split subtorus through which every
  homomorphism from a split torus factors uniquely);
- a homomorphism `fromBase : S_ℓ → splitPart` with
  `fromBase ≫ inclusion ≫ t_ℓ = i_ℓ`;
- the statement that `inclusion ≫ t_ℓ` is a maximal split torus of `G_ℓ`.

`quasiSplitExtensionTorus` constructs such data when `i` is a split subtorus.
It takes the largest split subtorus of `T_ℓ` given by
`exists_largestSplitSubtorus_of_isClosedSubgroup`. Base change preserves the
closedness of `t` and the representation of the centralizer, using
`torusCentralizer_baseChange`. The split torus `S_ℓ` therefore maps into `T_ℓ`
and factors through the largest split part. For maximality, let a split
subtorus `j : U → G_ℓ` contain the split part. Then `U` centralizes `S_ℓ`,
because `S_ℓ` factors through the split part and so through `U`, and `U` is
commutative. Hence `j` factors through `T_ℓ` as a closed subgroup. Maximality
of the largest split subtorus inside `T_ℓ` then shows that the inclusion of
the split part into `U` is an isomorphism. These arguments concern only the
torus inclusions and hold for every field extension `ℓ/k`. When `G` is
quasi-split connected reductive, `S` is a maximal split torus and `T = Z_G(S)`
is a maximal torus. The split part is then KP's `S_ℓ`, a maximal `ℓ`-split
torus of `G_ℓ` contained in `T_ℓ`.

## The direction maps

For a split `S`, `QuasiSplitExtensionTorus.direction` is the real-linear map
`V(S) → V(splitPart)`. It is base change of cocharacters on `S`
(`splitCocharacterBaseChange`), followed by the cocharacter map of
`fromBase`.

`direction_factor` takes a homomorphism `s : S → T` with `s ≫ t = i`. It
states that `direction` followed by the cocharacter map of `inclusion` equals
`scalarExtensionDirection ℓ s : V(S) → V(T_ℓ)`. Thus the map
`scalarExtensionDirection` of the module
`Langlands.Geometry.Building.Admissible.ScalarExtension` factors through
`V(S_ℓ)`. The proof first shows `fromBase ≫ inclusion` is the base change of
`s`, by cancelling the closed immersion `t_ℓ`. It then checks naturality of
cocharacter base change on pure tensors.

`reducedDirection` is the induced map from the reduced translation space of
`i` to that of `inclusion ≫ t_ℓ`. It is the composite of the existing
split-torus base change of reduced translation spaces
(`splitTranslationBaseChange`) and the reduced map of the split-torus
inclusion `fromBase` (`splitTorusTranslationMap`). `reducedDirection_mk`
states that on representatives it is the class of `direction`.
`reducedDirection_injective` states that it is injective. The base-change
factor is a linear equivalence. The second factor is injective because every
root of `i_ℓ` is the restriction along `fromBase` of a root of
`inclusion ≫ t_ℓ`. A vector whose image is killed by all roots of the larger
torus is therefore killed by all roots of `S_ℓ`. This is the linear part of KP's apartment
injection for the common extension of the valuation. For separately
normalized integer valuations the linear part of the apartment map is
`e(ℓ/k)` times this map.
