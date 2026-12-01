# Positive-depth quotients of a split torus

Module `Langlands.Geometry.Building.PositiveDepth.SplitTorusStatement`, at an arbitrary universe
`u`. It states `SplitTorusPositiveDepthStatement` and does not prove it.

## Objects

`F` is a nonarchimedean local field of either characteristic with residue field `𝔣 = 𝓀[F]` of
order `q`, and `I` is a finite type with `d = Nat.card I` elements.
`T = splitTorus.commGroupScheme (Spec F) I` is the split torus `Gₘ^I` over `F`, and
`P = ParahoricBuildingData.ofTorus T _` its parahoric-building data
(`TorusParahoricBuildingConstruction`), which satisfy the apartment axioms
(`ofTorus_satisfiesApartmentAxioms`). `P_{x,r}` and `P_{x,r+}` are `P.positiveDepthGroup x r` and
`P.positiveDepthGroupPlus x r` of [`Definitions`](Definitions.md), the Moy–Prasad groups of the
minimal congruent filtration. The quotients `P_{x,r}/P_{x,s}` are the coset types
`P_{x,r} ⧸ (P_{x,s} ∩ P_{x,r})`; their cardinality is the index, and no normality is needed to
state it.

## The statement

For every point `x` of the apartment of `P`:

1. for `0 < r ≤ s`, `P_{x,r}/P_{x,s}` has `q^((⌈s⌉ - ⌈r⌉) d)` elements (`⌈·⌉₊` is the natural
   ceiling);
2. for every positive integer `n`, `P_{x,n}/P_{x,n+}` has `q^d` elements;
3. for every `r > 0` that is not an integer, `P_{x,r}/P_{x,r+}` has one element;
4. `HasWeaklyInducedMaximallySplitTorus F T`: the maximally split maximal torus of `T_K`, `K` the
   maximal unramified extension, is weakly induced;
5. the pair `(r, s) = (3/2, 3)` satisfies alternative (1) of KP §13.5 (with item 4, and
   `3 ≤ 2 · 3/2`) and neither alternative (2) nor alternative (3), and `P_{x,3/2}/P_{x,3}` has
   `q^d` elements;
6. the pair `(r, s) = (2, 4)` satisfies alternative (1) (`4 ≤ 2 · 2`) and alternative (2)
   (`2 = 0 + 2` and `4 ≤ 0 + 2 · 2`), and `P_{x,2}/P_{x,4}` has `q^(2d)` elements.

Alternatives (2) and (3) are written out as in `MoyPrasadAlternative`
(`KPMoyPrasadIsomorphismStatement`): (2) is `∃ r₀ n, r₀ < 1 ∧ 0 < n ∧ r = r₀ + n ∧ s ≤ r₀ + 2n`,
(3) is `s ≤ 2r ∧ 2r ≤ r + 1`. For `(3/2, 3)`, (2) would force `n = 1`, `r₀ = 1/2` and
`3 ≤ 5/2`, and (3) would need `3 ≤ 5/2`. The pair `(2, 4)` does not satisfy (3), since
`4 > 3`.

## Mathematical content

A split torus is induced, so its minimal congruent filtration is the standard one (KP
Corollary B.10.13, printed p. 692, PDF p. 723): over `K`, `T(K)_r = (1 + 𝔪_K^⌈r⌉)^I` for `r > 0`,
with the valuation normalized by `ord_F`. A torus has no relative roots, so
`P_{x,r} = T(F)_r = T(K)_r ∩ T(F) = (1 + 𝔪^⌈r⌉)^I`, independently of `x`. For `1 ≤ a ≤ b`, the
index of `1 + 𝔪^b` in `1 + 𝔪^a` is `q^(b-a)`; this gives item 1. For `s > r` close to `r`,
`⌈s⌉ = ⌈r⌉ + 1` if `r` is an integer and `⌈s⌉ = ⌈r⌉` otherwise, so `P_{x,r+} = P_{x,s}` gives
items 2 and 3. For `I` empty, `d = 0` and every count is `1`. The Lie side has the same shape:
the root-free `LieFiltrationData` `splitTorusLieFiltration` of the same data
(`KPSplitTorusLieFiltration`) has lattice `𝔪^⌈r⌉ Lie(Gₘ^I)_𝒪` at depth `r`. For nonempty `I`, its
jumps occur exactly at integral depths (`splitTorus_lieFiltrationPlusReal_lt_iff`); for empty
`I`, the Lie filtration is constant zero. The statement concerns the groups only.

Items 5 and 6 test the alternatives of KP Theorem 13.5.1 separately: for `(3/2, 3)` only the
weakly induced alternative applies, and `(2, 4)` lies in the overlap of alternatives (1) and (2),
where KP Theorem 13.5.1 (3) says the two constructions agree.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §13.5 and Theorem 13.5.1,
printed pp. 474–476 (PDF pp. 505–507); Definition 13.2.1 for `P_{x,r}`; Definition B.10.8
(printed p. 690, PDF p. 721) and Corollary B.10.13 (printed p. 692, PDF p. 723) for the minimal
congruent filtration of weakly induced tori. Definition
B.10.8 is used as amended in `kaletha-prasad-2024-corrections` (version of 1 November 2024,
PDF p. 50), which specifies that the tori `R` in B.10.8 (2) are induced and adds B.10.8 (4),
`T(k)_r = T(K)_r ∩ T(k)`.
