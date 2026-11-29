# Ordered open cells pulled back along a model homomorphism

Module `Langlands.GroupScheme.IntegralModel.OrderedCellPullback`,
namespace `Langlands.GroupScheme.IntegralModel`.
All declarations are at an arbitrary universe `u`.

## Setting

`R` is a discrete valuation ring which is a Henselian local ring with separably
closed residue field, and `K` is its fraction field. `G` is a group scheme over
`Spec K`, and `M`, `M₀` are integral models of `G` (`IntegralModel R K G`) with a
homomorphism of models `π : M.Hom M₀ (𝟙 G)` extending the identity of `G`. For
`i : Fin n` there are group schemes `A i` over `Spec K` with homomorphisms
`incl i : A i ⟶ G`, two integral models `N i` and `N₀ i` of `A i`, homomorphisms of
models `φ i : (N i).Hom M (incl i)`, `φ₀ i : (N₀ i).Hom M₀ (incl i)` and transitions
`τ i : (N i).Hom (N₀ i) (𝟙 (A i))`. Ordered multiplication is
`RelativeRoot.orderedMultiplication`, and `RelativeRoot.productFactorMap` is the map
of finite products induced by factor homomorphisms.

This is the situation of a refinement of a model with an ordered open cell (in
Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), §8.5, the models of
positive depth refine the depth-zero model and inherit its big cell). The results
of this module are internal to the Library: they are the form of that inheritance
used here, proved from the integral-point isomorphism criterion.

## Statements

- `Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCell.prop_finiteProduct_hom`: a morphism property of schemes that is stable under
  composition and base change, contains identities and respects isomorphisms holds
  for the structure morphism of a finite product `∏ᶜ A` of group schemes indexed by
  `Fin n` if it holds for every factor.
- `finiteProductBaseChangeIso_productFactorMap`: for `b : C ⟶ S` and factor
  homomorphisms `p i : A i ⟶ A' i` over `S`, the base change of
  `productFactorMap p`, conjugated by the canonical comparisons
  `finiteProductBaseChangeIso`, is `productFactorMap` of the base-changed
  homomorphisms.
- `factor_comp_eq`: `(φ i).hom ≫ π.hom = (τ i).hom ≫ (φ₀ i).hom`.
- `orderedMultiplication_comp_π`: the ordered multiplication of the `φ i` followed by
  `π` equals `productFactorMap τ` followed by the ordered multiplication of the
  `φ₀ i`.
- `cellPullbackLift`, with `cellPullbackLift_fst` and `cellPullbackLift_snd`: the
  morphism from `∏ᶜ (N i).group` to the pullback of `π` and the coarse ordered
  multiplication, whose components are the refined ordered multiplication and
  `productFactorMap τ`.
- `comp_hom_injective`: two integral sections of `M` with the same composite with
  `π` are equal.
- `isIso_cellPullbackLift`: assume that the ordered multiplication of the `φ₀ i` is
  an open immersion, that `M` is smooth, and that for every integral section `g` of
  `M` and every family `y` of integral sections of the `N₀ i` whose ordered product
  is the image of `g` in `M₀`, every `y i` is the image of an integral section of
  `N i` under `τ i`. Then `cellPullbackLift` is an isomorphism.
- `isOpenImmersion_orderedMultiplication_of_cellPullback`: under the same
  hypotheses, the ordered multiplication of the `φ i` is an open immersion.

- `exists_cellLift_of_factorization`: assume that the ordered multiplication of the
  `φ₀ i` is an open immersion and that every integral section `g` of `M` has, in
  `G(K)`, the form `∏ᵢ incl i (zᵢ)` (ordered as in `List.ofFn`) for integral sections
  `zᵢ` of the `N i`. Then the lifting hypothesis of `isIso_cellPullbackLift` holds.
- `isOpenImmersion_orderedMultiplication_of_factorization`: under that factorization
  hypothesis, with the coarse open immersion and `M` smooth, the ordered multiplication
  of the `φ i` is an open immersion.

The factor models `N i` need not be smooth: only flatness of the product enters.

## Implemented proof

`Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCell.prop_finiteProduct_hom` transports `prop_pi_hom` for the family indexed by
`ULift (Fin n)` through `finiteProductUniverseIso`.
`finiteProductBaseChangeIso_productFactorMap` is checked on the projections of the
limit fan `finiteProductIsLimit`, using `finiteProductBaseChangeIso_hom_π`,
`finiteProductBaseChangeIso_inv_π` and `productFactorMap_π`.

`factor_comp_eq` follows from `hom_eq_of_generic`, since both sides have the same
generic fibre by the `generic_comm` fields of the homomorphisms of models; then
`orderedMultiplication_comp_π` is `orderedMultiplication_map`.
`comp_hom_injective` combines `integralPointMap_injective` with the naturality
`integralPointMap_naturality` of `π`, whose generic map is the identity.

For `isIso_cellPullbackLift`, the pullback square in `Over (Spec R)` maps under the
forgetful functor to a pullback square of schemes. The first projection of the
pullback is therefore an open immersion into `M` (base change of the coarse
ordered multiplication), and the second projection is affine (base change of the
affine morphism `π`). Hence the pullback is affine and smooth over `Spec R`, and the
product of the `N i` is affine and flat by `Langlands.BruhatTits.IntegralModels.OrderedIntegralOpenCell.prop_finiteProduct_hom`. The theorem
`IntegralPointIsoCriterion.isIso_of_isIso_baseChange_of_forall_exists_comp_eq`
then reduces the claim to two facts.

- Generic fibre: `π`, the `τ i` and hence (by
  `finiteProductBaseChangeIso_productFactorMap`) the product map `productFactorMap
  τ` become isomorphisms after base change to `Spec K`, because the
  generic identifications make them the identity of `G` and of the `A i`. The base
  change of the second projection is an isomorphism, as the pullback of the
  isomorphism `π_K` (`Functor.map_isPullback`, `IsPullback.isIso_snd_of_isIso`).
  Since `cellPullbackLift` followed by the second projection is `productFactorMap
  τ`, its base change is an isomorphism.
- Integral points: an integral section of the pullback is a pair of an integral
  section `g` of `M` and an integral section `z` of the coarse product with the
  same image in `M₀`. By `comp_orderedMultiplication` the image of `z` is the
  ordered product of its coordinates, so the hypothesis lifts each coordinate to an
  integral section of `N i`. The family of lifts, reassembled by
  `finiteProductPointsEquiv`, maps to `z` (`finiteProductPointsEquiv_symm_productFactorMap`);
  its ordered product in `M` and `g` have the same image in `M₀` by
  `orderedMultiplication_comp_π` and the pullback condition, so they are equal by
  `comp_hom_injective`. `pullback.hom_ext` concludes.

`isOpenImmersion_orderedMultiplication_of_cellPullback` writes the refined ordered
multiplication as `cellPullbackLift` followed by the first projection: an
isomorphism followed by an open immersion.

`exists_cellLift_of_factorization` compares two families of integral sections of the
coarse factors: the given `y` and the images `τ i (zᵢ)` of a factorization of `g`. Their
ordered products in `M₀` have the same generic point, namely that of `g`
(`integralPointMap_orderedPoints`, the naturality of `π` and of the `τ i`), so they are
equal by `integralPointMap_injective`. An open immersion is a monomorphism, so the two
families, reassembled into sections of the product by `finiteProductPointsEquiv`, are
equal (`comp_orderedMultiplication`); hence `y i = τ i (zᵢ)`.
