# Inner twisting on the algebraic fundamental group: the proof

## Statement proved

`Langlands.Stabilization.Singular.innerFundamental` proves
`Langlands.Stabilization.Singular.InnerFundamentalStatement` (module
`Langlands.Stabilization.Singular.InnerFundamental`) at universe `u`.

Let `k` be a field and `E` a separable closure of `k`. Let `a : Choice k J` and
`b : Choice k G` be presentations of the algebraic fundamental groups of `J` and `G`: a maximal
torus `T_a` or `T_b` together with a simply connected cover of the derived subgroup. Let
`φ : J_E ≅ G_E` be an isomorphism. Assume it is inner geometric (`IsInnerGeometric`): every
Galois conjugate `ᵟφ` is `φ` followed by an inner automorphism of `G_E`. A torus isomorphism
`t : (T_a)_E ≅ (T_b)_E` is a matching (`MatchesTori`) when `(i_a)_E ≫ φ` and `t ≫ (i_b)_E` are
conjugate by a point of `G_E`. The theorem gives:

- a matching exists;
- there is a unique `ℤ`-linear equivalence `e : a.atChoice E ≃ b.atChoice E` with
  `e [ν] = [ν ≫ t]` for every matching `t` and every cocharacter `ν` of `(T_a)_E`;
- this `e` commutes with the Galois representations `a.galoisRepresentation E` and
  `b.galoisRepresentation E`.

Here `a.atChoice E` is the quotient `X_*((T_a)_E) / image X_*((T_{a,sc})_E)`.

The statement has no explicit reductivity hypothesis. The proof takes connected reductivity of
`J` and `G` from the presentations themselves: the field `isConnectedReductive` of
`IsSimplyConnectedDerivedCover`, through `a.isCover` and `b.isCover`.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §3.1, p. 378
and §9.6, p. 394, uses this invariance of the dual-centre data under inner twisting. The
argument is the one of Kaletha–Prasad, Construction 11.3.1, for the independence of
`π_1(G) = X_*(T)/X_*(T_sc)` from the maximal torus. The tori are conjugate over a separable
closure. Conjugation lifts to the simply connected cover. The Weyl group acts trivially on the
quotient. Here the inner twist `φ` is composed with these conjugations. The Library proves the
same-group case as
`Langlands.GroupScheme.AlgebraicFundamentalGroup.algebraicFundamentalGroupComparison`, through
`Choice.comparison_of_conjugators`. The proof below follows that structure, with matchings in
place of conjugators.

## Proof

The auxiliary results are in the namespace `Langlands.Stabilization.Singular`. Write `_E` for
base change along `algebraBaseMap k E`.

1. **Existence of a matching** (`exists_matchesTori`, for `[IsSepClosure k E]`). By
   `Choice.isMaximalSplitTorus_baseChange`, `(i_a)_E` is a maximal split torus of `J_E` and
   `(i_b)_E` one of `G_E`. Then `(i_a)_E ≫ φ.hom` is a maximal split torus of `G_E` by
   `IsMaximalSplitTorus.comp_iso` (module `Langlands.GroupScheme.Rational.SplitRankTransport`).
   `G_E` is smooth, affine and connected by `connectedReductiveFieldExtensionStatement`. So
   `smoothMaximalSplitTorusConjugacy` gives `g` and a torus isomorphism `e` with
   `(i_a)_E ≫ φ.hom ≫ int(g) = e ≫ (i_b)_E`. Then `CommGroupScheme.isoOfGroupIso e` is a
   matching.

2. **Inverse matchings** (`MatchesTori.symm`). If `t` matches through `φ`, then `t.symm` matches
   through `φ.symm`, in the direction from `b` to `a`. Apply `HomConjugate.symm`, precompose with
   `t⁻¹` (`HomConjugate.precomp`) and postcompose with `φ⁻¹` (`HomConjugate.postcomp`).

3. **Coroot preservation** (`MatchesTori.mem_corootImage`). If `t` matches with conjugating
   point `g`, then `ν ≫ t` lies in the coroot image of `b` for every `ν` in the coroot image of
   `a`. The covers stay simply connected covers of the derived subgroups over `E`
   (`IsSimplyConnectedDerivedCover.fieldBaseChange`). Apply
   `IsSimplyConnectedDerivedCover.exists_comp_eq_comp_iso` to the isomorphism
   `φ ≪≫ int(g) : J_E ≅ G_E`. It gives `ψ : (C_a)_E ⟶ (C_b)_E` over this isomorphism. For a coroot
   `m ≫ (scToTorus_a)_E`, the homomorphism `m ≫ (scInclusion_a)_E ≫ ψ` lifts
   `(m ≫ (scToTorus_a)_E ≫ t) ≫ (i_b)_E` through the cover of `G_E`. The verification uses the
   fibre-product square `subgroupIntersection_condition` and the matching equation. Then
   `Choice.mem_corootImage_of_lift` concludes.

4. **Independence of the matching** (`MatchesTori.exists_isConjugationComparison` and
   `MatchesTori.projection_eq`). Let `t` and `t'` be matchings with points `g` and `g'`. Then
   `(g' g⁻¹, t.symm ≪≫ t')` is a geometric conjugation of `T_b` into itself
   (`b.IsConjugationComparison E b`). The computation uses `innerIso_mul_hom` and
   `innerIso_inv_hom`. By `Choice.IsConjugationComparison.sub_mem_corootImage` (the Weyl group
   input of the same-group comparison, with reductivity `b.isCover.isConnectedReductive`),
   `ξ ≫ (t.symm ≪≫ t') - ξ` lies in the coroot image of `b`. With `ξ = ν ≫ t` this gives
   `[ν ≫ t'] = [ν ≫ t]` in `b.atChoice E`.

5. **Galois transport** (`MatchesTori.exists_galois`). For `σ` in `E ≃ₐ[k] E`, set
   `t' = D_a⁻¹ ≫ σ^*(t) ≫ D_b`. Here `σ^*` is base change along `galoisBaseMap k E σ`, and
   `D_a`, `D_b` are the canonical descent isomorphisms (`CommGroupScheme.descentBaseChangeIso`).
   Base change the matching along `σ` (`HomConjugate.baseChange`), postcompose with `D_G` and
   precompose with `D_a⁻¹`. Naturality of the descent isomorphisms
   (`descentBaseChangeIso_naturality` for `i_a` and `i_b`) turns this into the conjugacy
   `(i_a)_E ≫ ᵟφ ~ t' ≫ (i_b)_E`, where `ᵟφ = D_J⁻¹ ≫ σ^*(φ) ≫ D_G`. The hypothesis
   `IsInnerGeometric E φ` at `σ`, precomposed with `(i_a)_E`, gives `(i_a)_E ≫ φ ~ (i_a)_E ≫ ᵟφ`.
   By transitivity `t'` is a matching through `φ`. Unfolding `transportCocharacter` shows that
   `t'` intertwines the Galois actions on cocharacters:
   `σ_b(ν ≫ t) = σ_a(ν) ≫ t'`.

6. **Assembly** (`innerFundamental`). Fix a matching `t₀` (step 1). By step 3 applied to `t₀`
   and to `t₀.symm` (step 2), postcomposition with `t₀` and with `t₀⁻¹`
   (`Choice.torusLatticeMap`, module `Langlands.GroupScheme.AlgebraicFundamentalGroupMapCoroots`)
   descend to linear maps `F` and `B` between the quotients (`Submodule.mapQ`). They are mutually
   inverse on representatives, so `LinearEquiv.ofLinearMap F B` is an equivalence `e` with
   `e [ν] = [ν ≫ t₀]`. Step 4 gives `e [ν] = [ν ≫ t]` for every matching `t`. Uniqueness: any
   `e'` with the matching property agrees with `e` on every class `[ν]`, through `t₀`. Galois
   equivariance on a class `[ν]`: take the matching `t'` of step 5. Then
   `e (σ_a [ν]) = [σ_a(ν) ≫ t'] = [σ_b(ν ≫ t₀)] = σ_b (e [ν])`, using
   `Choice.galoisRepresentation_projection` twice.

The development check of `innerFundamental` reports only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
