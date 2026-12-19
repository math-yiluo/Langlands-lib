# Cocharacters of the torus of a Levi face of the connected centralizer

This module collects the facts about cocharacters that the construction of
actual heights on the Levi subgroups `L_Q` of the faces (Waldspurger,
*L'endoscopie tordue n'est pas si tordue: intégrales orbitales*, §4.4,
pp. 146–147; `LeviFaceHeightStatement` in
`Langlands.Endoscopy.Weighted.CentralizerFace`) needs: combinations of
cocharacters of a commutative group scheme, negation closure of the realized
root set, connected reductivity of `D`, integral models of the cocharacters of
`A_R`, and a reductive model of `L_Q`.

Notation follows `CentralizerFace`: `P` is a `CentralizerPoint` with connected
centralizer `D = P.D`, `C` a `CentralizerModel` (a reductive model `K_η` of `D`
over `𝒪_F` with a maximal torus `T*` of `D` and its torus model), `L` a
`CentralizerLevi`, `Rr : RootRealization i₀ R` a root realization through the
torus `A₀` with `i₀ : A₀ → D`, `V` a `LeviTorus` with torus `A_R` and
`f = V.f : A_R → A₀`, and `FLv : FaceLevi Rr V Q` the Levi subgroup `L_Q` of a
face `Q`, the centralizer of the cocharacter `ν ≫ f`.

## Combinations of cocharacters (namespace `Langlands.GroupScheme`)

- `range_groupHom_comp_le_centralizer j ν τ`: for a commutative group scheme
  `A`, a homomorphism `j : A → G` and cocharacters `ν, τ` of `A`, the image of
  `τ ≫ j` lies in the dynamic centralizer of `ν ≫ j`. Proof: the image of
  `τ ≫ j` lies in the image of `j`, which centralizes `ν ≫ j` because `A` is
  commutative (`range_le_centralizer_groupHom_comp`).
- `groupHom_zsmul_add_comp j ν τ n`: the cocharacter `n • ν + τ` of `A`
  followed by `j` is `Dynamic.cocharacterCombination (ν ≫ j) (τ ≫ j) _ n`, the
  cocharacter `t ↦ (ν ≫ j)(t)ⁿ (τ ≫ j)(t)`. Proof: compare on points
  (`hom_ext_points`), using `Dynamic.comp_cocharacterCombination`,
  `comp_groupHom_add`, `comp_groupHom_zsmul` and `MonObj.mul_comp`.

## Facts on the data of the centralizer (namespace `Langlands.Endoscopy.Weighted`)

- `RootRealization.neg_mem Rr hneg`: if the relative roots of `i₀`
  (`relativeRoots i₀`) are closed under negation, so is the realized root set
  `R`. Proof: by `Rr.roots`, an element of `R` either lies in the padding set
  `Rr.padRoots`, which is closed under negation, or lies in `Rr.space` and pairs
  with cocharacters as a relative root `χ`; then `-α` pairs as `-χ`
  (`inner_neg_left`).
- `CentralizerModel.isConnectedReductive C`: `D` is connected reductive. It is
  isomorphic, by the generic isomorphism of the model, to the base change to `F`
  of the reductive group scheme `C.model.group` over `𝒪_F`
  (`IsReductive.isConnectedReductive_baseChange`, `IsConnectedReductive.of_iso`).
- `CentralizerLevi.range_le_range_torus L V`: the image of `A_R` in `D` (the
  homomorphism `f ≫ i₀`) lies in the maximal torus `T*` (the image of `C.t`).
  Proof: `T*` is its own centralizer in the connected reductive group `D`
  (`maximalTorusCentralizer`), and `A_R` centralizes `T*`: the centralizer of
  `A_R` is the Levi `L.R` (`V.centralizer`), which contains `T*` through `L.tR`
  (`L.torus`).
- `CentralizerLevi.exists_integral_cocharacter hI1 L V ν`: assume
  `IntegralModel.TorusModelCocharacterStatement` (every `F`-cocharacter of the
  generic fibre of a torus over `𝒪_F` extends to a cocharacter over `𝒪_F`).
  Then for every cocharacter `ν` of `A_R` there is a cocharacter
  `χ : 𝔾_{m,𝒪_F} → C.model.group` whose generic fibre
  (`Dynamic.baseChangeCocharacter` followed by `C.model.genericIso`) is
  `ν ≫ f` followed by `i₀`. Proof: by `range_le_range_torus` the cocharacter
  `ν ≫ f ≫ i₀` factors through `T*` as a cocharacter `ζ`
  (`RelativeLevi.exists_cocharacter_lift_of_torus_range_le`); the torus model of
  `T*` is a torus over `𝒪_F` (`relativeTorus_of_commutative_reductive`), so the
  hypothesis extends `ζ` to `𝒪_F`; composing with the integral inclusion
  `C.torusIntegral` of the torus model gives `χ`, and its generic fibre is
  computed with `C.torusIntegral.generic_comm`.
- `FaceLevi.exists_model FLv χ hχ`: if `χ` is a cocharacter of
  `C.model.group` whose generic fibre is `ν ≫ f` followed by `i₀`, with `ν` the
  cocharacter of `FLv`, then `L_Q = FLv.group` has a reductive model `Z` over
  `𝒪_F` whose integral points are the points of `L_Q(F)` whose image in `D(F)` is
  integral for `C.model`. Proof: `FLv.incl` is a closed subgroup
  (`Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer`) and, after
  transport along the generic isomorphism, represents the dynamic centralizer of
  the generic fibre of `χ`; `IntegralModel.DynamicCentralizer.model` is then a
  model of `L_Q`. It is reductive as the centralizer of the split torus `𝔾_m`
  acting through `χ` on a reductive group (`isReductive_splitTorusCentralizer_overRing`,
  with `torusCentralizer_gm_eq_dynamicCentralizer` and the smoothness of the
  centralizer, `Dynamic.smooth_affineCentralizer_overRing`). Its integral points
  are described by `map_mem_integralPoints` and `mem_integralPoints_of_map_mem`
  of the inclusion `IntegralModel.DynamicCentralizer.inclusion`, a closed
  subgroup.
