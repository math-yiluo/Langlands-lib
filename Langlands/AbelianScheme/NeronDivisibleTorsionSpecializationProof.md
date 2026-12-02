# Proof of `NeronDivisibleTorsionSpecializationStatement`

Module `Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationProof`. The theorem
`Langlands.AbelianScheme.neronDivisibleTorsionSpecialization` proves the Library statement
`Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationStatement` (module
`Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationStatement`, imported unchanged):

Let `W` be a discrete valuation ring with fraction field `L`, `A` and `J` abelian varieties over
`L` with homomorphisms `f : J ⟶ A` and `i : A ⟶ J`, `N` a Néron model of `A` over `W`, and `ℓ`
a prime invertible in `W`. Let `W'` be a strictly Henselian discrete valuation ring with fraction
field `L'`, an `L`-algebra, with a local homomorphism `W → W'` compatible with `W → L → L'`.
Assume that every sequence `a 0, a 1, …` of points of `A` over `Spec L' ⟶ Spec L` with
`a 0 ^ (ℓ ^ ν) = 1` and `a (r + 1) ^ ℓ = a r` consists of restrictions of `L`-points. Let `N'` be
a Néron model of `J_{L'}` over `W'` and `ε` the endomorphism of `N'` whose generic fibre is
`(f ≫ i)_{L'}`. Let `τ` be an embedding over `k = ResidueField W` of the residue field `k'` of
`W'` into `k̄ = AlgebraicClosure k`, `γ = Spec τ ≫ (Spec k' ⟶ Spec W')`, `j' : G' ⟶ N'_γ` a
relative identity component with a split semiabelian presentation of `G'`, and `ε₀` the
restriction of `ε_γ` to `G'`. Then for every relative identity component
`j : G ⟶ N.geometricSpecialFibre` there is `ψ : G ⟶ G'` such that for every `k̄`-point `x` of
`G'` with `x ^ (ℓ ^ m) = 1` there is a `k̄`-point `y` of `G` with `ψ(y) = ε₀(x)`.

No hypothesis beyond the statement is added. Points are written multiplicatively. The
auxiliary results named below without a namespace are in the namespace
`Langlands.AbelianScheme.NeronDivisibleTorsionSpecialization` of this module.

## Proof

Write `β : Spec W' ⟶ Spec W`, `s : Spec L' ⟶ Spec L`, `c = γ` and `g = geometricSpecialPoint W`.

1. **The geometric point.** `residueFieldPoint_apply` shows that `c` maps every point to the
   closed point of `Spec W'` (the image of `Spec k'` is the closed point), and
   `geometricSpecialPoint_eq_comp` shows `g = c ≫ β` from the hypothesis on `τ` (both are
   `Spec` of ring maps `W → k̄`, which agree by `ResidueField.map_residue`).
2. **The homomorphism `ψ`.** By the Library theorem `neronModelExistence`, `A_{L'}` has a Néron
   model `N₁` over `W'`. The Library theorem `NeronBaseChange.exists_baseChangeHom` gives
   `F₁ : N_{W'} ⟶ N₁` whose generic fibre is the canonical identification
   `NeronBaseChange.genericBaseChangeIso`, and `NeronModel.exists_hom_extension` gives
   `G₁ : N₁ ⟶ N'` extending `i_{L'}`. Put `F = F₁ ≫ G₁`. The comparison of special fibres
   `fibreComparison β F c` is the composite of the canonical isomorphisms
   `N_g ≅ N_{c ≫ β} ≅ (N_{W'})_c` (`GeometricSemiabelianDescent.commBaseChangeEqIso`,
   `commBaseChangeCompIso`) with `F_c`; `commRestrictPoints_fibreComparison` computes it on
   points: restricting an integral point `p` of `N` along `g` and applying the comparison is
   restricting `F(p_{W'})` along `c` (`NeronBaseChange.pointsMap`). The Library theorem
   `IsRelativeIdentityComponent.exists_comp_eq` restricts the comparison to `ψ : G ⟶ G'`
   (`exists_comp_eq_hom`). `exists_identityComponent_hom` packages `ψ` with the following
   consequence (`comp_groupHom_eq_of_pointsMap_eq`), which reduces the theorem to producing
   points: if `j(y)` is the reduction of `p`, `j'(x)` is the restriction of an integral point
   `xt` of `N'` along `c`, and `F(p_{W'}) = ε(xt)`, then `ψ(y) = ε₀(x)`. Indeed
   `j'(ψ(y)) = comparison(j(y))` is the restriction of `F(p_{W'}) = ε(xt)` along `c`, which is
   `ε_c(j'(x)) = j'(ε₀(x))` (the Library lemma
   `NeronBaseChange.postcompPoints_baseChange_comp_commRestrictPoints`), and `j'` is a
   monomorphism, being an open immersion.
3. **Roots of `x`.** `exists_pow_eq_of_splitSemiabelian`: the `k̄`-points of `G'` are
   `ℓ`-divisible, since `ℓ ≠ 0` in `k̄` (`NeronBaseChange.natCast_ne_zero_algebraicClosure`). For
   a point `x`, its image in the abelian quotient of the presentation is an `ℓ`-th power by
   `algClosedPointDivisibility`; a preimage `h₀` of the root exists by
   `Langlands.exists_point_lift_of_locallyOfFiniteType_surjective` (the quotient map is smooth and
   surjective); `x h₀^{-ℓ}` lies in the kernel, a split torus whose `k̄`-points are divisible
   (`SplitSemiabelianTateRank.kernel_pow_surjective`), and multiplying `h₀` by a root of it
   gives a root of `x`. `exists_root_sequence` then gives `x = x_0, x_1, …` with
   `x_{r+1} ^ ℓ = x_r`.
4. **Lifting to `N'(W')`** (BLR §7.3, Lemma 2 and Proposition 3). For a smooth commutative group
   scheme `H` over a strictly Henselian local ring `R`, a field-valued point `c` over the closed
   point, and `n` invertible in `R`:
   - `commRestrictPoints_eq_one_of_torsion`: an `n`-torsion section of `H` with trivial
     restriction along `c` is trivial. The `n`-torsion scheme of `H` is étale over `R`
     (`Langlands.GroupScheme.torsion_etale_of_smooth`), in particular formally unramified and
     locally of finite type; it need not be of finite type, since `H` is only assumed smooth.
     Sections of a formally unramified morphism locally of finite type over a local ring are
     determined by their composite with `c` (`eq_of_fieldPoint_comp_eq`): the diagonal of such
     a morphism is an open immersion, and the section `(σ, τ)` of the fibre product meets its
     image at the closed point; an open subscheme of the spectrum of a local ring containing the
     closed point is everything, so `(σ, τ)` factors through the diagonal and `σ = τ`;
   - `exists_commRestrictPoints_eq_of_torsion`: every `n`-torsion point of `H_c` is the
     restriction of an `n`-torsion section. Over the étale torsion scheme, the point gives a
     residue-field point at the closed point (the residue field extension is trivial since
     `k'` is separably closed,
     `Langlands.AlgebraicGeometry.residueFieldMap_surjective_of_etale`), which lifts to a
     section by Hensel's lemma
     (`Langlands.CommutativeAlgebra.HenselianSections.exists_section_of_smooth`) and agrees
     with the given point by
     `Langlands.AlgebraicGeometry.eq_of_comp_eq_of_residueFieldMap_surjective`
     (`exists_section_of_fieldPoint`).

   `exists_compatible_lifts` applies these to `H = N'` and the points `j'(x_r)`, of order
   dividing `ℓ^{m+r}`. In its proof, for each `r` a section `xt_r` with `xt_r ^ (ℓ^{m+r}) = 1`
   restricting to `j'(x_r)` is chosen, and `xt_{r+1} ^ ℓ = xt_r` because both sides are
   `ℓ^{m+r}`-torsion with the same restriction. The lemma returns the sections `xt_r` with
   `xt_0 ^ (ℓ^m) = 1`, `xt_{r+1} ^ ℓ = xt_r` for all `r`, and the restriction equality only at
   index zero: the restriction of `xt_0` along `c` is `j'(x_0) = j'(x)`, which is all that
   steps 5–8 use.
5. **Rationality.** `genericRestrictHom f N'` sends an integral point of `N'` to its generic
   fibre, read as a point of `J` over `s` through `baseChangePointsEquiv`, followed by `f`. The
   points `a r = genericRestrictHom f N' (xt_r)` satisfy `a 0 ^ (ℓ^m) = 1` and
   `a (r+1) ^ ℓ = a r`, so the hypothesis gives `L`-points `b_r` restricting to `a r`. By the
   Néron mapping property on points (`NeronModel.genericPointsHom_bijective`) `b_r` comes from an
   integral point `p_r` of `N` with `N.geometricPointsHom s p_r = a r`; since
   `geometricPointsHom` is injective (`NeronModel.geometricPointsHom_injective`),
   `p_{r+1} ^ ℓ = p_r`, `p_0 ^ (ℓ^m) = 1` and `p_r ^ (ℓ^r) = p_0`.
6. **The identity component.** `exists_lift_of_divisible`: in a smooth quasi-compact group
   scheme over a field, the Library theorem
   `IdentityComponent.exists_pos_pow_lift_of_isOpenImmersion` (finiteness of the component
   group) gives `e > 0` such that the `e`-th power of every rational point factors through a
   given open subgroup. Write `e = ℓ^d e'` with `ℓ ∤ e'`. If `z_0 ^ (ℓ^m) = 1` and
   `z_r ^ (ℓ^r) = z_0` for all `r`, then `z_0 ^ e' = z_d ^ e` factors through the subgroup, and
   since `e'` is prime to the order of `z_0`, `z_0` is a power of `z_0 ^ e'`
   (`exists_pow_eq_self_of_coprime`). Applied to the reductions `z_r` of `p_r` in the geometric
   special fibre of `N` (smooth and quasi-compact since `N` is) and to the open immersion `j`,
   this gives `y` with `j(y)` the reduction of `p_0`.
7. **Comparison of `F(p_0)` and `ε(xt_0)`.** `pointsMap_eq_of_geometricPointsHom_eq` shows
   `F(p_{0,W'}) = ε(xt_0)` in `N'(W')`. Both are compared after restriction to the generic
   fibre (`NeronModel.genericPointsHom_bijective`): by `NeronModel.genericPointsHom_naturality`
   for `G₁` and for `ε`, the two sides become `i_{L'}` of the generic fibre of `F₁(p_{0,W'})`
   and `(f ≫ i)_{L'}` of the generic fibre of `xt_0`. After `baseChangePointsEquiv` and
   `restrictBase`, the isomorphism in `Over (Spec L)` from `Spec L'` with structure morphism `s`
   to the terminal object of `Over (Spec L')` viewed over `Spec L` by postcomposition with `s`
   (its underlying morphism is the identity of `Spec L'`; it is cancelled as an epimorphism),
   the Library theorem
   `NeronBaseChange.geometricPointsHom_pointsMap` identifies the first with `i` applied to the
   restriction of `p_0`, which is `a 0`, and the second is `i` applied to `a 0` by definition.
8. **Conclusion.** Step 2 applied to `p_0`, `xt_0`, `x = x_0` and `y` gives `ψ(y) = ε₀(x)`.

## Provenance

The statement is a derived one (see the page of
`Langlands.AbelianScheme.NeronDivisibleTorsionSpecializationStatement`). The proof follows the
route given there, from Bosch, Lütkebohmert and Raynaud, *Néron Models* (Springer, 1990;
literature ID `bosch-lutkebohmert-raynaud-1990-neron-models`):

- §7.3, Lemma 2 (b) and Proposition 3 (printed p. 179): for `ℓ` prime to the residue
  characteristic the `ℓ`-torsion of a smooth commutative group scheme of finite type is étale,
  and over a strictly Henselian discrete valuation ring reduction is bijective on its points.
  Step 4 proves this bijectivity for a field-valued point over the closed point, not only for
  the residue field, and for a smooth commutative group scheme without the finite-type
  hypothesis; its uniqueness argument uses only that the torsion scheme is formally unramified
  and locally of finite type (the Néron model `N'` to which it is applied is of finite type);
- §7.4, Proposition 3 and its proof (printed pp. 182–183), where torsion points of the special
  fibre are compared through their lifts and the Néron model.

The divisibility of the points of a semiabelian variety (step 3) and the finiteness of the
component group (step 6) are standard facts, supplied by the Library results named above. The
map `ψ` is the one described on the statement's page: the restriction to identity components of
the special fibre, along `γ`, of the extension `N_{W'} ⟶ N'` of `i_{L'}`; here that extension
is the composite of the base change comparison `F₁` and the extension `G₁` of `i_{L'}`.
