# The inverse system of the finite levels `u_{E/F,n}`

Module `Langlands.Endoscopy.Rigid.GerbeInverseSystem`, namespace `Langlands.Endoscopy.Rigid`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632, §3.1 (printed pp. 570–572). The objects `Level F K`, `LevelMaps i`, `levelR i`,
`LevelU i`, `transitionMaps`, `transitionR`, `transitionU`, `U F K` and `levelProj` are
defined in `Langlands.Endoscopy.Rigid.Gerbe`; this module proves properties of them that
Kaletha uses without comment when he forms `u = lim u_{E/F,n}`: the index set is directed,
the transition maps (3.2) form an inverse system of finite groups with surjective transition
maps, and the limit is compact with surjective projections.

`F` is a field and `K` a Galois extension of `F` (`[IsGalois F K]`); surjectivity statements
assume in addition `[IsSepClosed K] [CharZero K]`, the situation of the paper (`F` local of
characteristic `0`, `K` a separable closure).

## Declarations

Directedness of the levels (no Galois hypothesis):

- `Level.sup' i j` is the level `(N ⊓ N', n m)`, i.e. `(E E'/F, n m)`; `Level.le_sup'_left`
  and `Level.le_sup'_right` show it lies above `i` and `j`.
- `Level.le_refl` and `Level.refinement_trans` from `LevelTransition` give reflexivity and
  transitivity of the order on levels.
- `Level.bot` is the level `(F/F, 1)` (subgroup `Γ`, order `1`), and `Level F K` is nonempty.

Inverse system laws:

- `quotMap_mk`, `quotMap_self`, `quotMap_comp_of_le`: the maps `Γ_{E'/F} → Γ_{E/F}` send the class
  of `σ` to the class of `σ`, are the identity for `i ≤ i` and compose.
- `transitionMaps_self`, `transitionMaps_comp_of_le`: the maps (3.2)
  `f ↦ (a ↦ ∏_{b ↦ a} f(b)^{m/n})` on `LevelMaps` are the identity for `i ≤ i` and satisfy
  `transitionMaps h₁ ∘ transitionMaps h₂ = transitionMaps h₃` for `i ≤ j ≤ k`, `h₃ : i ≤ k`.
- `transitionU_of_le_self`, `transitionU_comp_of_le`: the same laws for `transitionU` on `LevelU`.

Surjectivity:

- `exists_units_pow_eq`: in a separably closed field of characteristic `0` every unit has a
  `d`-th root for `d > 0`.
- `transitionR_surjective_of_charZero`, `transitionU_surjective_of_charZero` (`[IsSepClosed K] [CharZero K]`): the
  transition maps `R_{E'/F}[m](K) → R_{E/F}[n](K)` and `u_{E'/F,m}(K) → u_{E/F,n}(K)` are
  surjective.

The limit `u(K)`:

- `LevelTopology` supplies `isClosed_uSubgroup`, the instance `compactSpace_U` and
  `continuous_levelProj`. The limit is compact and the projections are continuous.
- `levelProj_apply` identifies the projection with evaluation at `i`.
- `U.ext_levelProj`: points of `u(K)` with equal projections are equal.
- `continuous_of_levelProj`: a map `X → u(K)` is continuous when all its projections are.
- `levelProj_surjective_of_charZero` (`[IsSepClosed K] [CharZero K]`): every projection
  `u(K) → u_k(K)` is surjective.

## Proofs

`le_sup'_left`/`right` use `N ⊓ N' ≤ N` and `n ∣ n m`. `quotMap_self` and `quotMap_comp_of_le`
reduce to representatives by `QuotientGroup.induction_on`, where both sides agree by
definition.

`transitionMaps_self`: for `i ≤ i` the fibre of `a` is `{a}` (by `quotMap_self`) and the
exponent is `n / n = 1`, so `Finset.prod_eq_single` gives `f(a)`.
`transitionMaps_comp_of_le`: the fibre of `a` under `Γ_{E''/F} → Γ_{E/F}` is partitioned by
the image in `Γ_{E'/F}` (`Finset.prod_fiberwise_of_maps_to`), the part over `b` being the fibre
of `b` (by `quotMap_comp_of_le`); then `(∏ f(c)^{l/m})^{m/n} = ∏ f(c)^{(l/m)(m/n)}` and
`(l/m)(m/n) = l/n` from the divisibilities `n ∣ m ∣ l`. The `transitionU` laws follow on
representatives of the quotient.

`exists_units_pow_eq` applies `IsSepClosed.exists_pow_nat_eq` (the polynomial `X^d - t` is
separable since `d ≠ 0` in `K`); the root is nonzero since `t` is.
`transitionR_surjective_of_charZero`: given `g ∈ R_{E/F}[n](K)`, choose for every `a ∈ Γ_{E/F}` a lift
`sec a ∈ Γ_{E'/F}` and an `(m/n)`-th root `r_a` of `g(a)`; the map `f` equal to `r_a` at `sec a`
and to `1` elsewhere has `f(b)^m = g(a)^n = 1`, so lies in `R_{E'/F}[m](K)`, and its image
at `a` is `r_a^{m/n} = g(a)` (`Finset.prod_eq_single`). `transitionU_surjective_of_charZero` lifts
through the quotient map.

`continuous_of_levelProj` is `continuous_induced_rng` with `continuous_pi`.

`levelProj_surjective_of_charZero`: for `y ∈ u_k(K)` and each level `j ≥ k` let `B_j` be the set of
families `x ∈ ∏ᵢ u_i(K)` with `x_k = y` that are compatible for all pairs `i ≤ i' ≤ j`. Each
`B_j` is closed and nonempty: lift `y` to `z ∈ u_j(K)` by `transitionU_surjective_of_charZero` and take
`x_i = transitionU (z)` for `i ≤ j` and `1` otherwise, which is compatible below `j` by
`transitionU_comp_of_le`. The family is directed (`B_{sup' j₁ j₂} ⊆ B_{j₁} ∩ B_{j₂}`), so
`IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed` gives `x` in all `B_j`.
Any pair `i ≤ i'` lies below `sup' k i'`, so `x` is compatible everywhere, i.e. `x ∈ u(K)`,
and `x_k = y`.
