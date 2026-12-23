# The Tate–Nakayama isomorphism of a torus over a nonarchimedean local field

For a nonarchimedean local field `F` with separable closure `K` and a torus `T` over `F`, the
Library's local duality of tori (`LocalDuality.torusDuality`) provides a unique local class map
`d : H¹(Γ, T(K)) ≃ (X_*(T_K)_Γ)_tor` (`LocalDuality.IsTorusClassMap`). Its inverse is the
Tate–Nakayama isomorphism `(Y_Γ)_tor → H¹(F, T)` used in Kaletha, *Rigid inner forms of real and
p-adic groups*, Ann. of Math. 184 (2016), Theorem 4.8 (the case `Z = 1`). This module records
the two properties of `d⁻¹` used there.

## Contents

- `exists_isTorusClassMap T hT`: the local class map exists (from `LocalDuality.torusDuality`).
- `IsTorusClassMap.tateNakayama`: for every level `i` whose subgroup fixes `X_*(T_K)`, every
  fundamental cocycle `c` of `i` for the invariant `GaloisCohomology.Local.invariant F K`, every
  torsion class `ξ` and every cocharacter `λ` representing `ξ`, there is a locally constant
  `1`-cocycle `zc` with `zc = c ∪ λ` (`tateNakayamaCochain i c λ`) and `d⁻¹(ξ)` its class
  (`LocalDuality.lcClass`). This is the explicit description of the Tate–Nakayama isomorphism
  by cup product with a fundamental class, read in Kaletha's normalization of the cup product
  (§4.3 of the article).
- `IsTorusClassMap.natural`: for a morphism `f : T → U` of tori, class maps `dT`, `dU`, and
  `λ ∈ X_*(T_K)` representing `ξ` with `f ∘ λ` (`latticeMap f λ`) representing `ξU`,
  `f_*(dT⁻¹ ξ) = dU⁻¹ ξU` (`LocalDuality.torusH1Map`).

The inverse `d⁻¹` is a group isomorphism `Multiplicative (Y_Γ)_tor ≃* H¹(Γ, T(K))`, so it is
additive and bijective as a map out of `(Y_Γ)_tor`.

## Proofs

`IsTorusClassMap.tateNakayama`: `Level.exists_torusClassMap`
(module `Rigid/TorusTateNakayama/Explicit`) gives a class map with the stated formula; by the
uniqueness in `LocalDuality.torusDuality` it is `d`.

`IsTorusClassMap.natural`: both sides are compared in the finite group `(X_*(U_K)_Γ)_tor`
through its complex characters (`LocalDuality.eq_of_forall_character_eq`), each of which is the
restriction of a fixed character `κU` of `X_*(U_K)`
(`LocalDuality.torsionRestriction_surjective_of_duality`). The naturality of local duality
(`LocalDuality.TorusNaturalityAt`, part of `LocalDuality.torusDuality`) supplies a fixed
character `κ` of `X_*(T_K)` that is the pullback of `κU` along `f`. The value of `κU` on
`dU(f_* y)` and of `κ` on `dT(y)` are both evaluation-cup values (`IsTorusClassMap`), equal by
`LocalDuality.torusCupDescent`; on `ξ = [λ]` the value of `κ` is `κ(λ) = κU(f ∘ λ)`, the value
of `κU` on `ξU`.
