# Reductive models of centralizers of split tori: reduction to cocharacters of torus models

Module `Langlands.GroupScheme.IntegralModel.TorusCentralizerModelReduction`. It proves two
theorems.

- `Langlands.GroupScheme.exists_factor_maximalTorus_of_isRepresentedBy_torusCentralizer`: over a
  field `k`, let `D` be connected reductive with a maximal torus `t : T ⟶ D`, let `r : R ⟶ D` and
  `tR : T ⟶ R` with `tR ≫ r = t`, and let `a : A ⟶ R` be a homomorphism from a commutative
  group scheme such that `r` represents `torusCentralizer (a ≫ r)`. Then `a ≫ r` factors through
  `t`: there is `f : A ⟶ T` with `f ≫ t = a ≫ r`. In words: if `R = Z_D(A)` contains `T`, then
  `A ⊆ T`.
- `Langlands.GroupScheme.IntegralModel.torusCentralizerModel_of_torusModelCocharacter`:
  `TorusModelCocharacterStatement.{u} → TorusCentralizerModelStatement.{u}`. The hypothesis
  (module `Langlands.GroupScheme.IntegralModel.TorusCocharacterStatement`) says that for a model
  `M` over `𝒪[F]` of a group `T` over a nonarchimedean local field `F` whose group is a torus over
  `𝒪[F]`, every cocharacter of `T` over `F` is the generic fibre of a cocharacter of `M.group`
  over `𝒪[F]`. The conclusion is the proposition of the module
  `Langlands.GroupScheme.IntegralModel.TorusCentralizerModel`: the centralizer `R = Z_D(A)` of a
  split torus `A`, containing a maximal torus `T` of `D` with a reductive model `𝒯 ⟶ 𝒟`, has a
  reductive model `ℛ ⟶ 𝒟` extending `r` with `𝒟(𝒪) ∩ R(F) = ℛ(𝒪)`.

This module does not prove `TorusModelCocharacterStatement`; it takes it as a hypothesis, so
the second theorem gives the target proposition as soon as that statement is proved.

## Origin

The proposition is the remark of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.3, p. 143, that `K_R = K ∩ R(F)` is a hyperspecial subgroup of `R(F)`
for a Levi subgroup `R` containing the maximal torus; see the Markdown of
`Langlands.GroupScheme.IntegralModel.TorusCentralizerModel`. The proof follows the route
sketched there: the model is the integral centralizer of a cocharacter, constructed by the
dynamic method of Conrad, *Reductive group schemes* (2014), §4.1, Theorem 4.1.7. It replaces
the schematic closure of `R` in `𝒟` by a direct comparison of integral points through the
closed inclusion `ℛ ⟶ 𝒟`.

## Proof of the factorization through the maximal torus

The image of `a ≫ r` is centralized by `t`: a point `y` of `T` gives the point `y ≫ tR` of `R`,
whose image under `r` lies in `torusCentralizer (a ≫ r)` because `r` represents that
centralizer; so `y ≫ t` commutes with every point of the image of `a ≫ r`. Hence
`SubgroupFunctor.range (a ≫ r) ≤ torusCentralizer t`. A maximal torus of a connected reductive
group over a field is its own centralizer (`maximalTorusCentralizer`, module
`Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof`), so the image of `a ≫ r` lies in
the range of `t`. As `t` is a closed immersion, it is a monomorphism that represents its range,
and `IsRepresentedBy.factorHom` gives the factorization `f` with
`IsRepresentedBy.factorHom_comp`.

## Proof of the reduction

Fix the data of `TorusCentralizerModelStatement` and a model morphism `φ : 𝒯 ⟶ 𝒟` extending
`t`.

1. **Fibres of `𝒟`.** As `𝒟.group` is reductive, its generic fibre, hence `D` through
   `𝒟.genericIso`, and its special fibre over the residue field `𝓀[F]` are connected reductive
   (`IsReductive.isConnectedReductive_algebraMap`, `IsConnectedReductive.of_iso`). In particular
   `D` is smooth, affine and connected, and `𝒟.group` is smooth and affine over `𝒪[F]`.
2. **A cocharacter with the same centralizer.** Since `A` is split,
   `IsSplitTorus.exists_cocharacter_centralizer_eq` (module
   `Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction`) gives a cocharacter `ν` of
   `A` with `Dynamic.centralizer (ν ≫ a ≫ r) = torusCentralizer (a ≫ r)`; hence `r` represents
   the dynamic centralizer of `ν ≫ a ≫ r`.
3. **`A ⊆ T`.** The first theorem gives `f : A ⟶ T` with `f ≫ t = a ≫ r`.
4. **`𝒯` is a torus over `𝒪[F]`.** `T` is commutative, so `𝒯.group` is commutative
   (`isCommMonObj_group`, module `Langlands.GroupScheme.IntegralModel.GenericCommutativity`); a
   commutative reductive group scheme is a torus (`relativeTorus_of_commutative_reductive`,
   module `Langlands.GroupScheme.Torus.CommutativeReductive`).
5. **Extending the cocharacter.** The hypothesis, applied to `𝒯` and the cocharacter `ν ≫ f` of
   `T`, gives a cocharacter `χ` of `𝒯.group` over `𝒪[F]` with generic fibre `ν ≫ f`. Put
   `χD = χ ≫ φ.hom`, a cocharacter of `𝒟.group`. Since `φ` extends `t`, the generic fibre of
   `χD`, transported by `𝒟.genericIso`, is `ν ≫ f ≫ t = ν ≫ a ≫ r`.
6. **The generic centralizer.** By step 2, `r` represents the dynamic centralizer of
   `ν ≫ a ≫ r` in `D`; so `r` is a closed subgroup
   (`Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer`), and, transported by
   `𝒟.genericIso`, its range is the dynamic centralizer of the generic fibre of `χD`
   (`IsRepresentedBy.comp_iso`, `Dynamic.centralizer_eq_comap_of_iso`).
7. **The model.** `ℛ = DynamicCentralizer.model 𝒟 χD r …` (module
   `Langlands.GroupScheme.IntegralModel.DynamicCentralizer`) is the dynamic centralizer of `χD`
   in `𝒟.group` with generic fibre identified with `R` through `r`, and
   `DynamicCentralizer.inclusion` is a model morphism `ℛ ⟶ 𝒟` extending `r` whose underlying
   morphism is a closed subgroup (`DynamicCentralizer.isClosedSubgroup_inclusion`).
8. **`ℛ` is reductive.** By `isReductive_of_reductive_localField` (module
   `Langlands.GroupScheme.IntegralModel.LocalReductivity`) it suffices that the generic fibre
   `R` and the special fibre of `ℛ.group` are connected reductive. Both are dynamic centralizers
   of cocharacters of connected reductive groups over a field, so `dynamicCentralizerReductive`
   applies: for `R`, the centralizer of `ν ≫ a ≫ r` in `D` (step 6); for the special fibre, the
   centralizer of the special fibre of `χD` in the special fibre of `𝒟.group`, since the
   dynamic centralizer commutes with base change (`Dynamic.isRepresentedBy_centralizer_baseChange`)
   and stays a closed subgroup (`IsClosedSubgroup.baseChange`).
9. **Integral points.** For `ℓ ∈ R(F)`: if `r(ℓ) ∈ 𝒟(𝒪)`, then `ℓ ∈ ℛ(𝒪)` because the
   inclusion `ℛ ⟶ 𝒟` is a closed subgroup (`Hom.mem_integralPoints_of_map_mem`); conversely a
   model morphism maps integral points to integral points (`Hom.map_mem_integralPoints`). Hence
   `𝒟.integralPoints.comap (rationalPoints.map r) = ℛ.integralPoints`.
