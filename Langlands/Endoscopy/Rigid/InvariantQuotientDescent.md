# Homomorphisms out of the quotient by the antidiagonal centre

Module `Langlands.Endoscopy.Rigid.InvariantQuotientDescent`.

## Source and purpose

In Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §3.4, the
relative invariant of two strongly regular points lives on the quotient `U` of
`T_sc × T'_sc` by the antidiagonal image of the centre of the simply connected cover. In the
proof of Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Proposition 5.6, this class is compared with classes of a torus `V` built from `T` and `T'`; that
needs a homomorphism `U → V` over `F` restricting to given maps on `T_sc` and `T'_sc`. This module
constructs it. Its results are derived lemmas, not numbered statements of the sources.

## Setting and notation

- `F` is a field of characteristic zero and `K` a separable closure. `T`, `T'`, `U`, `V` are
  commutative group schemes over `F`; `CommGroupScheme.prod T T'` is the product with projections
  `prodFst`, `prodSnd` and inclusions `prodInl`, `prodInr`.
- `IsInvariantQuotient F K i j left right` (module `Langlands.Endoscopy.TransferFactor.InvariantQuotient`)
  says that `U` is a torus, that every `K`-point of `U` is `left(x) right(y)`, and that
  `left(x) right(y) = 1` exactly when `i(x) = z⁻¹` and `j(y) = z` in `C(K)` for a central `z`.
- `affinePointsTarget X f A` is the map on `A`-points induced by `f`.

## Contents

- `affinePointsTarget_prodSum_apply`: on `K`-points, `prodFst ≫ left + prodSnd ≫ right` sends
  `p` to `left(p₁) right(p₂)`, where `p₁`, `p₂` are the images of `p` under the projections.
- `prodInl_comp_prodSum`, `prodInr_comp_prodSum`: the factor inclusions followed by
  `prodFst ≫ left + prodSnd ≫ right` are `left` and `right`.
- `affinePointsTarget_prodSum_inl_mul_inr`: on `K`-points, `prodFst ≫ left + prodSnd ≫ right`
  sends `inl(x) inr(y)` to `left(x) right(y)`.
- `exists_hom_of_isInvariantQuotient` (`F` of characteristic zero, `K` a separable closure): let
  `U` be an invariant quotient through `left`, `right`, let `T`, `T'`, `V` be tori, and let
  `a₁ : T → V`, `a₂ : T' → V` satisfy `a₁(x) a₂(y) = 1` for all `K`-points `x`, `y` with
  `i(x) = z⁻¹`, `j(y) = z` for some central `z ∈ C(K)`. Then there is a homomorphism
  `m : U → V` over `F` with `left ≫ m = a₁` and `right ≫ m = a₂`.

## Proof

The first three results are computations with `comp_groupHom_add`, `comp_groupHom_comp` and the
identities `prodInl ≫ prodFst = 𝟙`, `prodInl ≫ prodSnd = 0` and their analogues for `prodInr`.

For `exists_hom_of_isInvariantQuotient`, let `P = T × T'`, `q = prodFst ≫ left + prodSnd ≫ right :
P → U` and `a = prodFst ≫ a₁ + prodSnd ≫ a₂ : P → V`. The map `q` is surjective on `K`-points by
the surjectivity condition of `IsInvariantQuotient` and `affinePointsTarget_prodSum_inl_mul_inr`,
and every `K`-point in the kernel of `q` lies in the kernel of `a` by the kernel condition and
the hypothesis on `a₁`, `a₂`. So `exists_baseChange_descent` (module
`Langlands.Endoscopy.Rigid.QuotientTorusDescent`) gives `φ̄ : U_K → V_K` over `K` with
`q_K ≫ φ̄ = a_K`.

The map `l = (· ≫ φ̄)` of cocharacter lattices is Galois equivariant. By
`exists_latticeSection_of_surjective` there are `n > 0` and `s` with `q_*(s ν) = n ν`, so
`n · l(σ ν) = l(σ q_*(s ν)) = l(q_*(σ s ν)) = a_*(σ s ν) = σ a_*(s ν) = n · σ l(ν)`, using that
the cocharacter maps of the `F`-morphisms `q` and `a` commute with the Galois action
(`torusAction_latticeMap`); since the cocharacter lattice of the torus `V` is torsion-free
(`ylat_smul_injective`), `l(σ ν) = σ l(ν)`. By `exists_hom_of_latticeMap` (module
`Langlands.Endoscopy.Rigid.RegularTorus`) there is `m : U → V` over `F` with cocharacter map `l`.
Then `q ≫ m` and `a` have the same cocharacter map; as `P_K` is a split torus, their base
changes to `K` agree (`hom_ext_of_cocharacters_over_field`), and base change to `K` is faithful
(`MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective`), so `q ≫ m = a`. Composing
with `prodInl` and `prodInr` gives `left ≫ m = a₁` and `right ≫ m = a₂`.
