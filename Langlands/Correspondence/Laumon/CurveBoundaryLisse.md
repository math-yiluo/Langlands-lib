# Direct images of lisse Weil sheaves on a smooth integral curve

Module `Langlands.Correspondence.Laumon.CurveBoundaryLisse`, namespace
`Langlands.Henniart.Laumon`. Let `C` be a smooth integral curve over a finite field `k₀`, not
necessarily geometrically connected, `ℓ` a prime invertible in `k₀`, `j : U ⟶ C` a nonempty
quasi-compact open and `F` a lisse Weil sheaf on `U`. At a closed point `x ∉ U`, the geometric
stalk of `j_* F` is the space of inertia invariants of the generic geometric stalk of `F` at `x`,
so its dimension is at most the rank of `F`, and when they agree `F` extends to a lisse sheaf
around `x`. The identification with inertia invariants comes from the computation of the stalk of
`j_* F` on a strictly henselian neighbourhood of `x` and its comparison with the fundamental
representation of the Weil sheaf, as in `Langlands.Correspondence.Laumon.BoundaryLisseExtension`. The module
`Langlands.Correspondence.Laumon.BoundaryLisseExtension` proves this for geometrically connected
curves; this module removes that hypothesis. Around `x` the curve has an affine open `A`, which is
geometrically connected over its field of constants `k'`, a finite extension of `k₀`. The
statement over `k'` for `A` gives the statement over `k₀` for `A` through the first piece of the
constant field decomposition (`Langlands.Correspondence.Laumon.ConstantFieldTransport`), and the
statement for `A` gives it for `C` because `j_*` commutes with restriction to `A`
(`Langlands.Correspondence.Laumon.DirectImageOpenRestriction`).

## Constant field

Let `C` be a smooth, geometrically connected, integral curve over a finite extension `k'` of
`k₀` (with `[k' : k₀] = m + 1`) whose structure morphism to `Spec k₀` factors through `Spec k'`,
`j : U ⟶ C` a nonempty quasi-compact open over `k₀` and over `k'`, and `F` a lisse Weil sheaf on
`U` relative to `k₀`.

- `finrank_stalk_directImage_le_of_isLisse_of_constantField`: for closed points `y ∈ U` and
  `x ∉ U`, `dim (j_* F)_x ≤ dim F_y`. The first piece of `F` relative to `k'` is lisse
  (`isLisse_constantFieldFunctor`), so `finrank_stalk_directImage_le_of_isLisse` applies to it;
  the first piece has the stalks of `F` (`finrank_stalk_constantFieldFunctor`), and its direct
  image has the stalks of `j_* F` (`finrank_stalk_directImage_constantFieldFunctor`).
- `exists_isLisse_upperStar_directImage_of_constantField_aux`: an open immersion `ι : W ⟶ C`
  over `k'` on which `j_*` of the first piece of `F` is lisse is an open immersion over `k₀` (with
  `W` over `k₀` through `k'`) on which `j_* F` is lisse
  (`isLisse_upperStar_directImage_of_constantFieldFunctor`).
- `exists_isLisse_upperStar_directImage_of_finrank_eq_of_constantField`: if moreover
  `dim (j_* F)_x = dim F_y`, then `j_* F` is lisse on an open immersion `ι : W ⟶ C` over `k₀`
  whose image contains `x` and consists of `x` and points of `U`. The same equality holds for the
  first piece, so `exists_isLisse_upperStar_directImage_of_finrank_eq` applies to it, and the
  previous item transports the conclusion.

## Restriction to an open

- `exists_finrank_stalk_directImage_le_of_isPullback`: let `j' ≫ f = f' ≫ j` be a cartesian
  square of schemes over `k₀`, with `j : U ⟶ C` and `j' : U' ⟶ A` quasi-compact open immersions
  and `f : A ⟶ C`, `f' : U' ⟶ U` open immersions; let `F` be a Weil sheaf on `U`, `x` a closed
  point of `C` and `x_A` a closed point of `A` with `f(x_A) = x`. Suppose that for a closed point
  `y_A` of `U'`, `dim (j'_* f'^* F)_{x_A} ≤ dim (f'^* F)_{y_A}`, and that in case of equality
  `j'_* f'^* F` is lisse on an open of `A` containing `x_A` and consisting of `x_A` and points of
  `U'`. Then there is a closed point `y` of `U` (the image of `y_A`) with the same two properties
  for `j_* F` at `x`. The stalks agree because `f^* j_* F` and `j'_* f'^* F` have isomorphic
  underlying sheaves (`upperStarDirectImageCarrierIsoOfIsPullback`, `finrank_stalk_eq_of_carrierIso`)
  and stalks are unchanged by pullback along `f` and `f'` (`finrank_stalk_upperStar`); the open
  `ι : W ⟶ A` becomes `ι ≫ f`, on which `j_* F` is lisse by
  `isLisse_upperStar_comp_directImage_of_isPullback`.

## The general curve

- `exists_finrank_stalk_directImage_le_of_isLisse`: let `C` be a smooth integral curve over
  `k₀`, locally of finite type, `j : U ⟶ C` a nonempty quasi-compact open, `F` a lisse Weil sheaf
  on `U` and `x` a closed point of `C` outside `U`. There is a closed point `y` of `U` with
  `dim (j_* F)_x ≤ dim F_y` such that, if the two agree, `j_* F` is lisse on an open
  immersion `ι : W ⟶ C` over `k₀` whose image contains `x` and consists of `x` and points of `U`.

  Proof. Choose an affine open `f : Spec R ⟶ C` around `x`
  (`Scheme.exists_affine_mem_range_and_range_subset`). It is a smooth integral curve over `k₀`,
  and `exists_constantField_of_smooth` gives a finite extension `k'` of `k₀` and a factorization
  `c : Spec R ⟶ Spec k'` of its structure morphism, with `c` smooth and geometrically connected.
  `c` is smooth of relative dimension one, since `Spec k' ⟶ Spec k₀` is formally unramified and
  locally of finite type (`smoothOfRelativeDimension_of_comp_of_formallyUnramified`), so
  `Spec R` is a curve over `k'`. The open `U' = U ×_C Spec R` of `Spec R` is nonempty because two
  nonempty opens of the irreducible `C` meet, and has a closed point `y_A`
  (`IsClosed.exists_closed_singleton`; closed points are the finite-type points). The
  restriction `f'^* F` of `F` to `U'` is lisse, the point of `Spec R` over `x` lies outside `U'`,
  and the two results of the section *Constant field*, applied to `Spec R` over `k'` and the open
  `U' ⟶ Spec R`, give the hypotheses of `exists_finrank_stalk_directImage_le_of_isPullback`.
