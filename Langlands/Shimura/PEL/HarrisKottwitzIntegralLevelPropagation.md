# Smoothness and properness across tame levels

Let `RU` and `RW` be representing schemes of the integral Harris moduli functors at tame
levels `U` and `W`, and let `f : U ⟶ W` be an arrow of tame levels. The structure morphism of
`RU` is the level map followed by the structure morphism of `RW`
(`IntegralRepresentation.structureMap_eq_levelMap_comp`). When `U` and `W` are sufficiently
small, `integralLevelMapFiniteEtale` makes the level map finite and étale, and
`integralLevelMap_surjective` makes it surjective. This gives four transfers.

- `smooth_structureMap_of_levelMap`: if `RW` is smooth, so is `RU`, since étale morphisms are
  smooth and smoothness is stable under composition.
- `smooth_structureMap_of_levelMap_of_smooth`: if `RU` is smooth and `RW` is locally of finite
  type, then `RW` is smooth. The base `Spec (𝒪_K ⊗ ℤ_(p))` is Noetherian, so `RW` is locally
  of finite presentation. Smoothness then descends along the smooth surjection onto the locally
  Noetherian scheme `RW` by `Langlands.GroupScheme.ReducedBaseSmooth.smooth_of_smooth_comp_of_surjective`.
- `isProper_structureMap_of_levelMap`: if `RW` is proper, so is `RU`, since finite morphisms
  are proper.
- `isProper_structureMap_of_levelMap_of_isProper`: if `RU` is proper and `RW` is separated and
  locally of finite type, then `RW` is proper. Universal closedness descends along the
  surjective level map (`UniversallyClosed.of_comp_surjective`). Only surjectivity of the level
  map is used here, so this transfer has no smallness hypothesis.

For tame levels `U` and `U₁`, `tameLevelInter U U₁` is the intersection `U ∩ U₁`, realized as
the Hecke level `CompactOpenLevel.heckeLevel U U₁ 1`. `tameLevelInterLeft` and
`tameLevelInterRight` are its inclusion arrows into `U` and `U₁`. It lies in `U`
(`tameLevelInter_le_left`), so it is sufficiently small when `U` is. Assume `IntegralRepresentabilityExistenceStatement`:
representing schemes exist at every sufficiently small level and are all separated,
locally of finite type and quasi-compact. Then a smooth (respectively proper) representing
scheme at a sufficiently small `U₁` gives a smooth (respectively proper) representing scheme at
`U ∩ U₁`, and hence
every representing scheme at `U` is smooth (respectively proper). These are
`smooth_structureMap_of_smooth_at_level` and `isProper_structureMap_of_isProper_at_level`.

`integralRepresentability_of_smooth_at_level` derives `IntegralRepresentabilityStatement`
from the existence statement and one smooth representing scheme at one sufficiently small
level. `integralDivisionProper_of_isProper_at_level` derives `IntegralDivisionProperStatement`
from the existence statement and, when the algebra is a division algebra, one proper
representing scheme at one sufficiently small level. So the good-reduction properties of the
integral models in
[Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992), §§5–6, pp. 389–393](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
need only be checked at a single sufficiently small tame level.
