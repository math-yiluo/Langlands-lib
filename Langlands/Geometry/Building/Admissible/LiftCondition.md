# The lift condition on homomorphisms of reductive groups (KP p.492)

This module states, as predicates, the condition that Kaletha–Prasad impose on a homomorphism
`f : G → H` of connected reductive groups before constructing `f`-admissible maps of buildings
(KP Chapter 14, printed p.492 / PDF p.523). It contains definitions only.

## The source

KP p.492: the image `f(G)` is the closed image of `f` with its reduced scheme structure, a
connected reductive subgroup of `H`. The map `f` factors as `G → f(G) → H`, a quotient map
(faithfully flat) followed by a closed immersion. Let `f' : G_sc → f(G)_sc` be the unique
homomorphism lifting `G → f(G)`. The condition is: for each `k_s`-simple factor (equivalently for
each `k`-simple factor) `G'` of `G_sc`, the restriction of `f'` to `G'` is either trivial or an
isomorphism onto its image. The Frobenius isogeny `SL_n → SL_n` in characteristic `p` and the
exceptional isogeny `SO_{2n+1} → Sp_{2n}` in characteristic 2 fail it. In characteristic zero it
always holds (KP p.492).

## The definitions

- `GroupScheme.IsQuotientHom q` for `q : G ⟶ I`: the underlying morphism of schemes is flat and
  surjective, the source's "quotient map, that is, faithfully flat".
- `GroupScheme.IsLiftOfImage f q j dG πG dI πI f'` bundles the data of the condition:
  `q ≫ j = f` with `q` a quotient map and `j` a closed immersion (`IsClosedSubgroup`);
  `IsSimplyConnectedDerivedCover dG πG` and `IsSimplyConnectedDerivedCover dI πI`, the Library's
  predicates saying that `πG : G_sc ⟶ G_der` is a simply connected central cover of the derived
  subgroup `dG : G_der ⟶ G` of the connected reductive group `G`, and likewise for `I`; and
  `f' ≫ πI ≫ dI = πG ≫ dG ≫ q`, so `f'` lifts `q`.
- `GroupScheme.SatisfiesLiftCondition f` holds if there are such data for which every almost
  simple closed normal subgroup `e : G' ⟶ G_sc` (`IsClosedSubgroup e`, the range of `e` normal,
  `IsAlmostSimple G'`) satisfies: `e ≫ f'` is trivial (its range is the trivial subgroup functor)
  or its underlying morphism of schemes is a monomorphism.

## Why this is the source's condition

The data are unique up to unique isomorphism, so the existential quantifier over them agrees
with the source's definite descriptions:

- If `q ≫ j = f` with `q` faithfully flat and `j` a closed immersion, then `j` identifies `I` with
  a closed subscheme of `H` whose underlying set is the image of `f`. It is reduced because `G` is
  reduced and `q` is faithfully flat. So `I` is the source's `f(G)`.
- Simply connected central covers of the derived groups are unique up to unique isomorphism
  (their universal property, `IsSimplyConnectedCover.universal`), and the lift `f'` of `q` is
  unique (KP p.492, "the unique homomorphism lifting").
- The `k`-simple factors of the simply connected semisimple group `G_sc` are exactly its almost
  simple closed normal subgroups in the sense of the Library's `IsAlmostSimple` (which follows
  Milne, *Algebraic Groups*, 19.7 as corrected): the smooth connected normal subgroups of
  `G_sc = ∏ G_i` are the products of some of the factors, and the decomposition into simple
  factors is unique (KP p.493, citing Borel, *Linear Algebraic Groups*, 14.10).
- A homomorphism of algebraic groups over a field is an isomorphism onto its image exactly when
  its kernel is trivial, that is, when it is a monomorphism.

## Scope

The predicates assert nothing about existence of the data; for connected reductive `G` and `H`
all of them exist. The module does not prove that the condition holds in characteristic zero.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, Chapter 14, printed p.492 /
PDF p.523 (the image `f(G)`, the factorization and the lift condition), and §14.1, printed
p.493 (use of the condition in the proof of Proposition 14.1.1). The authors' corrections of
1 November 2024, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no change to
Chapter 14.
