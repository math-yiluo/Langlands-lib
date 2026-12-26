# Tame descent of the Moy–Prasad Lie lattices: reduction to positive depth

Module `Langlands.Endoscopy.Weighted.FacetKPTamePositive`.

## Statement

`KPLieTameDescentPositiveDepthStatement` is the case of positive depth of
`KPLieTameDescentStatement` (module `Langlands.Endoscopy.Weighted.FacetKPTame`). Its
hypotheses are exactly those of `KPLieTameDescentStatement`: a valid building assignment `𝔅`
with unramified descent; nonarchimedean local fields `F` and `l` with `l/F` finite Galois, the
valuation of `l` extending that of `F`, ramification index `e` (`IsRamificationIndex F l e`,
that is `ord_l(t) = e · ord_F(t)` for `t ∈ F^×`) not divisible by the residue characteristic;
a connected reductive group `G` over `F`; a Galois building action `ρ` of `Gal(l/F)` on
`B(G_l)`; a tame descent embedding `ι : B(G) → B(G_l)` for `ρ`; proofs `hP`, `hPl` of the
apartment axioms of the data of `G` and of `G_l`, and adjoint-compatibility proofs `hL`, `hLl`
of the constructed filtrations `kpLieFiltration`. The only change is that the depth `r` is
real with `0 < r`. The conclusion is the same: for every `y ∈ B(G)` and `X ∈ Lie(G)`
(`GenericLie 𝒪[F] G`),

`X ∈ 𝔤(F)_{y,r}` (`lieFiltrationOnBuilding hL y r`) exactly when its image
`GenericLie.baseChangeMap 𝒪[F] 𝒪[l] l G X` lies in `𝔤(l)_{ι(y), e r}`
(`lieFiltrationOnBuilding hLl (ι y) (e * r)`).

Mathematical origin: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Theorem 12.9.2 (the identification `B(G) = B(G_l)^{Gal(l/F)}`, printed p. 464) and
Proposition 12.9.4 (printed pp. 464–465): for the maximal unramified extensions `K ⊆ L` of `F`
and `l`, a point `x ∈ A(S) ⊆ A(T_L)` and a concave function `f` with `f(0) > 0`, the group
`G(L)_{x,F}` of the pulled-back function `F` is `Gal(L/K)`-stable with fixed points
`G(K)_{x,f}`, and the same holds for the smooth models. In Lie-algebra form through §13.3.1
(`𝔤_{x,r} = Lie(𝒢_{x,r})`, printed p. 470) and unramified descent (§13.3.3), this gives the
comparison of the lattices at depth `r` over `F` and `e r` over `l`, the factor `e` coming from
`ord_l = e · ord_F` on `F^×`. The hypothesis `f(0) > 0` of Proposition 12.9.4 is `r > 0` at a
constant depth, which is the range of this statement.

## Reduction to positive depth

`kpLieTameDescent_of_positiveDepth` proves
`KPLieTameDescentPositiveDepthStatement → KPLieTameDescentStatement`. This is the extension of
the lattices to all real depths in KP §13.3.1 (printed p. 470): the identity
`𝔤_{x,r+n} = 𝔪^n 𝔤_{x,r}` for `n ∈ ℕ` (KP Proposition 8.5.16, printed p. 319) determines
`𝔤_{x,r}` for every real `r` from its values at positive depths.

### Lemmas on periodic Lie filtration data

Let `L` be Lie filtration data over a nonarchimedean local field `K` that is periodic
(`IsPeriodic`: `𝔤_{x,t+1} = 𝔪 𝔤_{x,t}` for `t ≥ 0`), and `ϖ` an irreducible element of `𝒪_K`.

* `smul_mem_pointwise_smul_iff_of_ne_zero`: for `a ≠ 0` in `𝒪_K` and an `𝒪_K`-submodule `M` of
  `Lie(H)`, `a V ∈ a M ↔ V ∈ M`. The proof cancels `a` in the `K`-vector space `Lie(H)`.
* `unit_smul_mem_iff`: multiplication by a unit `c ∈ K^×` of valuation one preserves membership
  in any `𝒪_K`-submodule, since `c` and `c⁻¹` lie in `𝒪_K`.
* `pow_smul_mem_lieFiltration_iff`: `ϖ^k W ∈ 𝔤_{x,t+k} ↔ W ∈ 𝔤_{x,t}` for `t ≥ 0`, by induction
  on `k`, using `𝔪 = (ϖ)` (`IsDiscreteValuationRing.irreducible_iff_uniformizer`), so that
  `𝔤_{x,t+k+1} = ϖ 𝔤_{x,t+k}`, and the cancellation lemma.
* `mem_lieFiltrationReal_iff_pow_smul`: for real `s` and every natural `N ≥ ⌈-s⌉₊`,
  `W ∈ lieFiltrationReal x s ↔ ϖ^N W ∈ 𝔤_{x,s+N}`. For `N = ⌈-s⌉₊` this is the definition of
  `lieFiltrationReal` with `𝔪^N = (ϖ^N)`; larger `N` follow from the previous lemma.
* `mem_lieFiltrationReal_iff_pow_smul_add`: `W ∈ lieFiltrationReal x s ↔
  ϖ^m W ∈ lieFiltrationReal x (s + m)`, by applying the previous lemma to both sides with
  `N' = ⌈-(s+m)⌉₊` on the right and `N' + m ≥ ⌈-s⌉₊` on the left.
* `mem_map_adjoint_iff` from [FacetKPTame](FacetKPTame.md): `X ∈ Ad(g) M ↔ Ad(g⁻¹) X ∈ M`.
* `mem_lieFiltrationOnBuilding_iff_pow_smul`: the same shift on the building,
  `Z ∈ lieFiltrationOnBuilding hL y s ↔ ϖ^m Z ∈ lieFiltrationOnBuilding hL y (s + m)`. Writing
  `y = g · x` with `x` in the apartment (`exists_smul_apartmentMap`),
  `lieFiltrationOnBuilding_smul_apartmentMap` identifies both sides with `Ad(g)` of the lattices
  at `x`, and `Ad(g⁻¹)` is `𝒪_K`-linear.
* `mem_lieFiltrationOnBuilding_iff_smul`: for `c ∈ K^×` of normalized order `m ∈ ℕ`
  (`localFieldOrder K c = m`), `Z ∈ lieFiltrationOnBuilding hL y s ↔
  c Z ∈ lieFiltrationOnBuilding hL y (s + m)`. With the uniformizer
  `LatticeTree.uniformizerInt K` (irreducible by `LatticeTree.uniformizerInt_irreducible`), whose
  image `SplitTorusValuation.uniformizerUnit K` has order one
  (`SplitTorusValuation.fieldOrderUnits_uniformizerUnit`), write `c = u ϖ^m`; the unit `u` has
  order zero, hence valuation one (`Plancherel.fieldOrderUnits_ker`), and the two previous
  shift lemmas apply.

### The reduction

Given `y`, a real `r` and `X`, put `n = ⌈-r⌉₊ + 1`, so that `r + n > 0`, and let
`ϖ = LatticeTree.uniformizerInt F`, with image `π ∈ F^×` of order one. The constructed
filtrations over `F` and `l` are periodic (`kpLieFiltration_isPeriodic`, module
`Langlands.Endoscopy.Weighted.FacetKPGraded`). Then

1. `X ∈ 𝔤(F)_{y,r} ↔ ϖ^n X ∈ 𝔤(F)_{y,r+n}` (`mem_lieFiltrationOnBuilding_iff_pow_smul`);
2. `ϖ^n X ∈ 𝔤(F)_{y,r+n} ↔` its image lies in `𝔤(l)_{ι(y), e(r+n)}`, by the positive-depth
   statement at depth `r + n`;
3. the image of `ϖ^n X` is `c · X_l` with `c` the image of `π^n` in `l^×`
   (`GenericLie.baseChangeMap_smul`), and `ord_l(c) = e n` by `IsRamificationIndex`;
4. `X_l ∈ 𝔤(l)_{ι(y), e r} ↔ c X_l ∈ 𝔤(l)_{ι(y), e r + e n}`
   (`mem_lieFiltrationOnBuilding_iff_smul`), and `e r + e n = e (r + n)`.
