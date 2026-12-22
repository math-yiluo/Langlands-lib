# Finite Galois descent of χ-data embeddings

`Langlands.Endoscopy.Cover.FiniteDescent` compares the χ-data embeddings
`T̂ ⋊ W → ᴸG` of Langlands–Shelstad, *On the definition of transfer factors* (Math. Ann. 278,
1987), §2.6, and the term `Δ_III₂` of §3.5, written over two fields of coefficients for the
lattices of the same torus. The intended case: `T` a torus over `F`, `K/F` Galois (in the
transfer-factor files `K` is a separable closure of `F`), and `E ⊆ K` a finite Galois extension
of `F` splitting `T`. The Weil group acts on the lattices of `T_K` through
`q : W → Aut(K/F)` and on the lattices of `T_E` through the finite quotient
`W → Gal(E/F)`, `w ↦ q(w)|_E`. The statements never ask `q` to be onto `Aut(K/F)`; the finite
quotient map is onto `Gal(E/F)` whenever `q` has dense image for the Krull topology.

The file contains definitions and statements (`Prop`-valued definitions). It does not prove
the statements.

## Generic transport

The data of LS §2.6 are a group `W` acting through `q : W → Γ` on a character lattice `X` and a
cocharacter lattice `Y`, a root pairing `P` on `(X, Y)` with a base `b`, χ-data `χ` with values
`χ_α : W → ℂ^×`, an embedding `j : T̂ = Hom(Y, ℂ^×) → GL_n(ℂ)` of the dual torus, root
homomorphisms `x_i` and a Γ-splitting `s₀`.

- `IsPairingTransport q q' ρX ρY ρX' ρY' P P' eX eY`: the isomorphisms `eX : X ≃ X'` and
  `eY : Y ≃ Y'` intertwine `ρX ∘ q` with `ρX' ∘ q'` and `ρY ∘ q` with `ρY' ∘ q'`, preserve the
  pairing `⟨eX a, eY b⟩' = ⟨a, b⟩`, and send the root and coroot of index `i` of `P` to those of
  `P'`.
- `dualTransport eY : Hom(Y, ℂ^×) → Hom(Y', ℂ^×)`, `t ↦ t ∘ eY⁻¹`, the induced isomorphism of
  dual tori.
- `ChiEmbeddingTransportStatement`: under `IsPairingTransport`, for bases `b`, `b'` of the same
  support (the same simple indices), χ-data with `χ'_{eX α}(w) = χ_α(w)` for every character
  `α ∈ X` and every `w` in the stabilizer `W_{+α}` (`plusStabilizer`), and embeddings with
  `j' ∘ dualTransport eY = j`: `s₀` is a Γ-splitting (`IsDualSplitting`) for the first data
  if and only if for the second, and for every `c : W → GL_n(ℂ)`, `c` is the matrix part of a
  χ-data embedding (`IsChiEmbedding`) for the first data if and only if for the second. The
  matrix part `c` is the same on both sides.
- `DeltaIIITwoCocycleTransportStatement`: the same transport for the pair of root pairings
  `P` (of `G`) and `PH` (of `H`, transported to the lattices of `T`), both carried by `eX`,
  `eY`. A function `a : W → T̂` is the cocycle of LS §3.5 (`IsDeltaIIITwoCocycle`: the two
  χ-data embeddings `c_G`, `c_H` satisfy `c_H(w) = j(a(w)) c_G(w)`) for the first data if and
  only if `dualTransport eY ∘ a` is for the second; `a` is a 1-cocycle (`IsDualCocycle`) if and
  only if its transport is; and `dualTransport eY` intertwines the two actions `dualAct` of `W`
  on the dual tori.

These are statements of pure algebra: no topology, no characteristic hypothesis and no
surjectivity of `q` enter. They reflect that `IsChiEmbedding` depends on `q` and the
representations only through the compositions `ρ ∘ q`, on the χ-data only through their values
on the stabilizers `W_{+α}`, and on the lattices only through the pairing, roots and coroots.
The χ-data are compared at every character, not only at the roots: the conditions of
`IsWeilChiDatum` evaluate `χ` at `-α` and at the conjugates `ρ(q(w))α` of a root `α`, which are
roots only when the root pairing is stable under the action of `W`, and the transport
statements do not assume that stability. In the intended use `χ' ∘ eX = χ` holds outright.

## Finite Galois descent

For fields `F ⊆ E ⊆ K` (`IsScalarTower F E K`) and a commutative group scheme `T` over `F`:

- `characterExtension F E K T : X^*(T_E) → X^*(T_K)`, extension of scalars of characters
  (through `StarActionFiniteStage.towerCharacterOf`); on cocharacters the Library's map is
  `cocharacterLattice.towerExtension F E K T`.
- `finiteWeilMap F E K q = (AlgEquiv.restrictNormalHom E) ∘ q : W → Gal(E/F)` for `E/F` normal,
  the action of `W` on the finite quotient.
- `chiRestriction F E K T χ`: for χ-data over `K` (functions on `K^×` attached to characters of
  `T_K`), the functions `χ_E(α, x) = χ(α_K, x)` on `E^×` attached to characters of `T_E`.
- `IsArtinRestriction q ρ R art artE`: `artE` takes values in `E^×` and agrees with `art` on the
  stabilizers `W_{+α}` of the roots `α ∈ R`.
- `characterPullback F E f`: the pullback `X^*(T_E) → X^*(T_{H,E})` along a homomorphism
  `f : T_H → T` of tori over `F`.
- `FiniteSplittingDescentStatement`: for `E/F` finite Galois, `K/F` Galois and `T_E` split,
  extension of scalars gives isomorphisms `eX : X^*(T_E) ≃ X^*(T_K)` and
  `eY : X_*(T_E) ≃ X_*(T_K)` preserving the pairing and with
  `eX(σ|_E · a) = σ · eX(a)`, `eY(σ|_E · ν) = σ · eY(ν)` for `σ ∈ Aut(K/F)`. For a maximal torus
  `i : T → G` of a connected reductive `G`: `α` is a root of `(G_E, T_E)` exactly when `eX(α)` is a
  root of `(G_K, T_K)`; every root datum of `(G_K, T_K)` (`IsSplitPairingOf`) is the transport of
  a root datum of `(G_E, T_E)` with the same index type, in the sense of `IsPairingTransport` for
  the actions of `W` through `finiteWeilMap F E K q` and `q`, with the same reducedness and with
  a base of the same support for each base; χ-data over `K` (LS §2.5, `IsChiDatum`) are exactly
  the functions whose restriction `chiRestriction` is χ-data over `E`; and every `a`-datum over
  `K` (`IsADatum`) has its values at the roots in `E`, forming an `a`-datum over `E`.
- `FiniteFieldChangeStatement`: for `F ⊆ E ⊆ E' ⊆ K` with `E`, `E'` normal over `F`, extension of
  scalars of characters and of cocharacters, restriction of χ-data and the finite quotient maps
  are transitive.
- `FiniteWeilMapStatement`: for `E/F` finite normal and `K/F` normal, if `q` is continuous for
  the Krull topology on `Aut(K/F)`, then `finiteWeilMap F E K q` is continuous for the Krull
  topology on `Gal(E/F)`, and it is onto when `q` has dense range. The Krull topology on
  `Gal(E/F)` is discrete, the fibres of the restriction `Aut(K/F) → Gal(E/F)` are cosets of the
  open subgroup fixing `E`, and the restriction is onto because `K/F` is normal; a dense image
  meets every nonempty open fibre. This turns `q` into the continuous surjection
  `W → Gal(E/F)` that the finite-level comparison of `Endoscopy.Cover` takes as input.

The mathematical content of the descent is classical (Borel, *Linear algebraic groups*, 2nd ed., Ch. III, §8,
"Diagonalizable groups and tori", in particular the equivalence 8.12 between diagonalizable
groups over `F` and finitely generated modules with continuous Galois action; LS §2.5). A character or cocharacter of `T_K` is fixed by `Aut(K/E)` and is the extension
of a unique one of `T_E` when `T_E` is split. The weight decomposition of the Lie algebra is
compatible with extension of scalars, so roots and coroots over `E` and `K` correspond. The
field `F_α` (the fixed field of the stabilizer of `α` in `Aut(K/F)`) lies in `E`, since
`Aut(K/E)` fixes `α`. Restriction `Aut(K/F) → Gal(E/F)` is onto for `K/F` normal. Hence the
conditions of LS §2.5 on `χ_α|_{F_α^×}`, which concern only `F_α^×` and the Galois action
through `Gal(E/F)`, are the same over `E` and `K`, and `a_α ∈ F_α ⊆ E`.

## Quasi-split choices

- `CommonSplittingFieldStatement`: for a separable closure `K` of `F` and two tori `T`, `T'`
  over `F` (`IsTorus`), there is a finite Galois extension `E ⊆ K` of `F`
  (`IntermediateField F K`) splitting both, and if `E ≤ E'` inside `K` and `E` splits `T`, so
  does `E'`. A torus splits over a finite Galois extension inside `K`: its character module is
  finitely generated with continuous Galois action (Borel, *Linear algebraic groups*, 2nd ed.,
  Ch. III, 8.12), so the action factors through a finite quotient `Gal(E/F)`;
  the compositum of two such fields splits both tori.
- `QuasiSplitChoiceDescentStatement`: for a nonarchimedean local field `F` (the setting of
  `TransferFactor.IsQuasiSplitChoice`), admissible choices `c` of LS §3 (over a separable
  closure `K` of `F`), connected reductive `G`,
  and a finite Galois extension `E ⊆ K` of `F` splitting the torus `T = c.torus`, there are the
  isomorphisms `eX`, `eY` of extension of scalars and root pairings `P` (of `G`) and `PH` (of
  `H`, on the lattices of `T`) over `E`, indexed by the same root types as `c.rootDatum` and
  `c.rootDatumH`, with bases of the same supports as `c.base` and `c.baseH`, such that:
  `IsPairingTransport` holds for both pairs with `W` acting through `finiteWeilMap F E K q` and
  `q`; `P` is the root datum of `(G_E, T_E)`; the restriction of `c.chi` is χ-data over `E`;
  `c.aData` takes values in `E` at the roots and gives `a`-data over `E`; and for every
  `a : W → T̂`, `a` is the cocycle of `Δ_III₂` (`IsDeltaIIITwoCocycle`) for `c` if and only if
  `dualTransport eY.symm ∘ a` is the cocycle for the data over `E` with the Weil-form χ-data
  `α ↦ c.weilChi (eX α)`, the dual torus embedding `c.dualTorus ∘ dualTransport eY`, and the same
  root homomorphisms and sections `s₀`, `sH`.

The statement uses only `IsQuasiSplitChoice` and `IsConnectedReductive G`. It needs no
surjectivity of `q`, no topology on `W` or on the coefficient fields, and no hypothesis on the
characteristic of `F`. It is the combination of `FiniteSplittingDescentStatement` (for `G`), of
the pullback of the root pairing of `H` along `eX`, `eY` (pure algebra, since `rootDatumH` lies on
the lattices of `T`), and of `DeltaIIITwoCocycleTransportStatement`.

## Use

The data over `E` given by `QuasiSplitChoiceDescentStatement` are the inputs of the
finite-level comparison `Cover.ChiComparisonLaw` (Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357, §§2.8, 4.2–4.5), whose classical side is `IsChiEmbedding` for a
map `q` with values in a finite Galois group. The matrix parts `c_G`, `c_H` of the χ-data
embeddings are the same over `K` and over `E`, so a comparison made over `E` is transported back
to `K` without change.
