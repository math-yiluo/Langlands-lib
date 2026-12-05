# Unramified descent of the quasi-split scalar extension

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
the opening paragraph of §7.11, printed p. 278 (PDF p. 309), together with
the embedding (7.9.2) of §7.9.2, printed p. 275 (PDF p. 306). The
1 November 2024 corrections, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave both passages unchanged.

## What the source says

Section 7.11 assumes that `k` is a discretely valued Henselian field with
perfect residue field and that Axiom 4.1.27 (unramified descent, printed
p. 165, PDF p. 196; proved in Chapter 9 of the source) holds. For a
maximal unramified extension `K` of `k`, part UR 1 of that axiom provides
a `G(k)`-equivariant embedding `B(G) → B(G_K)` whose image is the set of
`Gal(K/k)`-fixed points, and part UR 2 identifies the apartment `A(S)` of
a maximal split torus `S ⊆ T` with `A(T_K)^{Gal(K/k)}`, where `T_K` is a
maximal `K`-split torus.

At the start of §7.11 the source takes a connected reductive `k`-group `G`
and a separable algebraic extension `ℓ/k`, lets `L` be a maximal
unramified extension of `ℓ` and `K` the maximal unramified extension of `k`
inside `L`, and notes that `L` is the compositum of `K` and `ℓ` and that
`Gal(L/ℓ)` is a subgroup of `Gal(K/k)`. It then says that the embedding
`B(G_K) → B(G_L)` of (7.9.2) induces an embedding `B(G) → B(G_ℓ)`, through
the descriptions of `B(G)` and `B(G_ℓ)` as fixed loci given by UR 1. When
`G` is quasi-split, §7.9.2 also gives a direct embedding `B(G) → B(G_ℓ)`
for finite separable `ℓ/k`. The present statement says that, for
quasi-split `G`, the two constructions agree: the square

```
B(G)    --θ-->  B(G_ℓ)
 | dK             | dL
 v                v
B(G_K)  --U-->  B(G_L)
```

commutes, where `θ` is the direct §7.9.2 embedding over `k`, `U` the
§7.9.2 embedding of the quasi-split group `G_K` for `L/K`, and `dK`, `dL`
the descent embeddings.

The statement is conditional on the descent data. It does not construct
`dK` and `dL`; it takes fixed-locus embeddings with the apartment
properties of UR 1 and UR 2 as inputs, and it is stated for a wider class
of field towers than the source uses. The source's situation, with `K`
and `L` maximal unramified, `L = Kℓ` and the descent embeddings of
Axiom 4.1.27, is an application once those embeddings are supplied with
the listed properties.

## The statement

`QuasiSplitUnramifiedDescentCompatibilityStatement` quantifies over the
following data.

Fields. Fields `k ⊆ ℓ ⊆ L` and `k ⊆ K ⊆ L` with both towers scalar
towers, `ℓ/k` finite separable, `K/k` and `L/ℓ` Galois (possibly
infinite), and `L/K` finite separable. The statement does not require
`L = Kℓ` or that `K` and `L` be maximal unramified extensions; any such
fields with the two index-one valuation conditions below are allowed.
Two further
fields `K₀` and `K₁` are the splitting fields of the pinnings: `K₀`
contains `ℓ` and is finite Galois over `k` and over `ℓ`; `K₁` contains `L`
and is finite Galois over `K` and over `L`.

Valuations. A surjective integer valuation `v` on `k` with Henselian
valuation ring (`hv`, `hH`), and a surjective integer valuation `vK` on
`K` with Henselian valuation ring (`hvK`, `hHK`). The field `ℓ` carries
`henselianExtensionValuation hv hH ℓ`, the integer-normalized extension
of `v`, and `L` carries `henselianExtensionValuation hvK hHK L`. The two
conditions on the vertical towers are index-one valuation restrictions:

- `hKk : vK.comap (algebraMap k K) = v`: the integer-normalized
  valuation of `K` restricts to `v` (ramification index `e(K/k) = 1`);
- `hLℓ`: the integer-normalized valuation of `L` restricts on `ℓ` to the
  integer-normalized valuation of `ℓ` (`e(L/ℓ) = 1`).

These equalities are all the statement assumes about the vertical
extensions. It assumes neither a perfect residue field nor separability
of the residue field extensions, so `K/k` and `L/ℓ` need not be
unramified in the usual sense.

The group and the lower map. A group scheme `G` over `k` (affine, smooth,
locally of finite type), building data `B : IntegerValuationBuildingData
v G`, a Galois-compatible pinning `P : GaloisCompatiblePinningData k K₀ G`
whose descended torus `T` represents the centralizer of `B.S` (`hj`) and
is a closed subgroup (`hjc`), and building data `C` of `G_ℓ` over the
normalized valuation of `ℓ` whose maximal split torus is a largest split
subtorus `a` of `T_ℓ` (`ha`, `hCa`). These are the arguments of
`quasiSplitFiniteSeparableExtension`, and
`θ = (quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa).embedding`.

The descent embeddings. Building data `BK` of `G_K = baseChanged k K G`
over `vK` and `CL` of `(G_ℓ)_L = baseChanged ℓ L (baseChanged k ℓ G)` over
the normalized valuation of `L`, and fixed-locus embeddings
`dK : UnramifiedBuildingFixedLocus B BK` and
`dL : UnramifiedBuildingFixedLocus C CL`. On apartments they are required
to be the standard maps:

- `BK.S` is a largest split subtorus `aK` of `T_K` (`haK`, `hBKa`), and
  `fK : (B.S)_K → BK.S` is the inclusion of the base change of `B.S`
  (`hfK`);
- `αK : B.Apartment →ᵃ[ℝ] BK.Apartment` is an affine map whose linear
  part, on the translation spaces `V(S)/V(S)^Φ` and `V(S_K)/V(S_K)^Φ`
  (quotients by `rootAnnihilator`), is induced by the natural cocharacter
  map `V(S) → V(S_K)` (`hαK`, using `splitCocharacterBaseChange` and
  `cocharacterMapReal fK`);
- `dK` agrees with `αK` on the apartment of `B.S` (`hdK`);
- every point `αK x` is fixed by `Gal(K/k)` in the coordinates of the
  apartment (`hαK_fixed`): `(αK x)_{b'}(σ g) = (αK x)_b(g)` whenever
  `n > 0`, `n • b` is the restriction to `BK.S` of a character `c` of
  `T_K`, and `n • b'` is the restriction of `σ c`. Here `σ ∈ Gal(K/k)`
  acts on `G(K)` by `rationalConjugate` and on the characters of `T_K` by
  `characterLattice.galoisRepresentation`; the condition says
  `(αK x)_{σ b}(σ g) = (αK x)_b(g)`, where `σ b` is the image of `b` under
  the automorphism of the characters of the Galois-stable largest split
  subtorus induced by `σ` (see the last paragraph of the section on
  apartment hypotheses below).

The same four conditions are imposed on `dL`, with `aL`, `fL`, `αL` and
`Gal(L/ℓ)` (`haL`, `hCLa`, `hfL`, `hαL`, `hdL`, `hαL_fixed`).

The upper map. A Galois-compatible pinning `PK :
GaloisCompatiblePinningData K K₁ G_K` whose torus represents the
centralizer of `BK.S` (`hjK`, `hjcK`), and building data `CL'` of
`(G_K)_L = baseChanged K L G_K` over the normalized valuation of `L` whose
maximal split torus is a largest split subtorus `aU` of the base change of
the torus of `PK` (`haU`, `hCaU`). Then
`(quasiSplitFiniteSeparableExtension hvK hHK PK BK hjK hjcK CL' aU haU hCaU).embedding`
is the §7.9.2 embedding `B(G_K) → B((G_K)_L)`. The isomorphism
`φ = towerBaseChangeIso k K L G ≪≫ (towerBaseChangeIso k ℓ L G).symm`
identifies `(G_K)_L` with `(G_ℓ)_L`; both are `G ×_k L`. An isomorphism
`τ : CL'.S ≅ CL.S` of the maximal split tori that is compatible with `φ`
(`hτ`) gives the comparison `CL'.buildingComparison CL τ φ hτ` of
`IntegerValuationBuildingComparison`, a bijection between the two
buildings of `G_L`. The map `U` of the square is this comparison composed
with the upper embedding.

Conclusion. For every `x : B.ReducedBuilding`,

`dL.embedding (θ x) = CL'.buildingComparison CL τ φ hτ (U₀ (dK.embedding x))`,

where `U₀` is the upper embedding. The pinning `PK` is arbitrary, so the
statement implies that for two choices of `PK` (with their data `CL'`,
`aU`, `τ`) the transported upper maps agree on the image of
`dK.embedding`. It says nothing about the upper maps away from that
image; their independence of the pinning on all of `B(G_K)` is a
separate result of §7.9.2 (resting on Proposition 6.1.22), stated in the
Library as `QuasiSplitScalarExtensionIndependenceStatement`.

## Why the descent embeddings carry apartment hypotheses

The structure `UnramifiedBuildingFixedLocus` records a `G(k)`-equivariant
embedding with image the fixed points of some action of the Galois group
on the building over `K` that is compatible with the action on rational
points. It records nothing about apartments, and the action is not tied to
the apartment coordinates. Such embeddings are not unique: for `SL₂` the
interior points of an edge of the tree have the Iwahori subgroup as
stabilizer, which fixes the edge pointwise, and `SL₂(k)` acts
transitively on edges, so a `G(k)`-equivariant self-bijection of the tree
may reparametrize every edge by one homeomorphism of the standard edge
fixing its endpoints. Composing `dK` with such a self-bijection of `B(G)`
gives another fixed-locus embedding with the same image. So the square
cannot hold for arbitrary fixed-locus embeddings. Take `ℓ = k` and
`L = K`, so that the horizontal maps are the identifications of `B(G)`
with `B(G_k)` and of `B(G_K)` with `B((G_K)_K)`, and let `dK` and `dL`
correspond to each other under these identifications, so that the square
commutes. Replacing only `dK` by its composite with a nontrivial edge
reparametrization keeps a fixed-locus embedding but breaks the square.
The hypotheses on `αK` and `αL` exclude such modifications: they fix
`dK` and `dL` on the apartment of the maximal split torus (see the proof
outline), and equivariance then fixes them everywhere.

The affine-with-natural-linear-part condition leaves a translation `u` of
the image. Equivariance under the normalizer of `S` in `G(k)` forces `u`
to be fixed by the relative Weyl group `W(k)`, but that alone does not
force `u = 0`. For the quasi-split unitary group `SU₃` of an unramified
quadratic extension `K/k`, let `α, β` be the simple roots over `K`; the
vector `u` of `V(S_K)` with `α(u) = 1` and `β(u) = -1` is fixed by
`W(k)`, which is generated by the reflection in `α + β`. Since `α(u)`
and `β(u)` are integers, translation by `u` maps the affine roots
`α + n`, `β + n`, `α + β + n` (`n ∈ ℤ`) of the apartment of `S_K` to affine
roots. But `u` is not `Gal(K/k)`-fixed, since the Galois group exchanges
`α` and `β`. The condition `hαK_fixed` excludes it: the vectors
of `V(S_K)/V(S_K)^Φ` fixed by `Gal(K/k)` are the image of `V(S)/V(S)^Φ`,
and in that image only `0` is fixed by `W(k)`.

Fixedness is tested through positive multiples of restricted characters
because restriction from the characters of `T_K` defined over `K` to the
characters of the largest split subtorus `S_K = BK.S` need not be
surjective. For example, if `T_K = R_{K'/K} 𝔾_m` for a finite separable
extension `K'/K` of degree `d > 1`, then `S_K = 𝔾_m`, the characters
defined over `K` are the multiples of the norm, and they restrict to
`d ℤ`. Every character `b` of `S_K` is nevertheless reached by a positive
multiple. Over a separable closure, `b` lifts to a character `c̃` of `T`,
because `S_K` is a subtorus. The Galois group acts on the characters of
`T` through a finite group `Γ`, and the sum `c` of the `Γ`-conjugates of
`c̃` is `Γ`-invariant, hence defined over `K`. Since `S_K` is split, `Γ`
acts trivially on its characters, so `c` restricts to `|Γ| • b`. Because
the character lattice of `S_K` is torsion-free, `n • b' = n • σ b`
forces `b' = σ b`, so `hαK_fixed` is exactly the condition
`(αK x)_{σ b}(σ g) = (αK x)_b(g)` for all `σ`, `b` and `g`.

## Relation to the descended scalar extension

The module `UnramifiedScalarExtension` defines
`scalarExtensionOfUnramifiedDescent`, the extension `B(G) → B(G_ℓ)`
obtained from any embedding `U : BK.ReducedBuilding ↪ CL.ReducedBuilding`
that is equivariant for `G(K) → G(L)` (`hU`) and intertwines the Galois
actions of `dK` and `dL` (`hσ`), and proves
`eq_scalarExtensionOfUnramifiedDescent`: any map `f` with
`dL.embedding (f x) = U (dK.embedding x)` for all `x` is its embedding.
Taking for `U` the map of the square, the conclusion of the present
statement shows that `θ` is the embedding of
`scalarExtensionOfUnramifiedDescent` whenever `hU` and `hσ` hold for `U`.
In this sense the §7.11 embedding equals the direct §7.9.2 embedding for
quasi-split groups.

## Proof outline

1. Both sides are `G(k)`-equivariant maps from `B.ReducedBuilding` to
   `CL.ReducedBuilding`, with `G(k)` acting on the target through
   `G(k) → G(ℓ) → G(L)`: `θ`, `dK`, `dL` and the upper embedding are
   equivariant, and the building comparison intertwines the actions
   through `φ`. Every point of `B(G)` is a `G(k)`-translate of a point of
   the apartment of `B.S`, so it suffices to compare the two sides on
   that apartment.
2. On the apartment both sides are affine maps into the apartment of
   `CL.S`. By `quasiSplitFiniteSeparableExtension_apartmentMap_vadd` the
   embedding `θ` has linear part `e(ℓ/k)` times the natural map, and the
   upper embedding has linear part `e(L/K)` times the natural map;
   `αK`, `αL` have the natural linear part, and the comparison acts on
   apartments by `apartmentComparison`
   (`buildingComparison_apartmentMap`). The normalized valuation of `L`
   restricts on `k` to `e(L/K)·v` by `hKk` and to `e(ℓ/k)·v` by `hLℓ`,
   so `e(L/K) = e(ℓ/k)` and the two linear parts agree.
3. It remains to compare the two sides at the Chevalley point `o` of `P`.
   By `quasiSplitFiniteSeparableExtension_chevalleyPoint`, `θ o` is the
   Chevalley point of `P.baseChangeTower ℓ`. The point `αL (θ o)` differs
   from the Chevalley point of `P` over `L` by a vector that is
   `Gal(L/ℓ)`-fixed (by `hαL_fixed`, since a pinning defined over `k` has a
   Galois-fixed Chevalley point) and `W(ℓ)`-fixed (by equivariance of
   `dL` under the normalizer of `C.S`), hence zero by the argument of the
   previous section. Likewise `αK o` is the Chevalley point of `P` over
   `K`.
4. By the independence of the §7.9.2 embedding from the pinning (KP
   §7.9.2 with Proposition 6.1.22, stated as
   `QuasiSplitScalarExtensionIndependenceStatement` for the extension
   `L/K` of `G_K`), `PK` may be replaced by the pinning induced by `P`.
   The upper embedding then sends the Chevalley
   point of `P` over `K` to the Chevalley point of `P` over `L`, which the
   comparison identifies with the point found in step 3.

This module states the result and does not prove it.
