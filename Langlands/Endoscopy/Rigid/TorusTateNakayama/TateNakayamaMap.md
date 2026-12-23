# The Tate–Nakayama isomorphism of a torus over a local field

Kaletha (*Rigid inner forms of real and p-adic groups*, §4.1 and the proof of Theorem 4.8)
uses, for a torus `T` over a local field `F` of characteristic zero with separable closure `K`
and `Y = X_*(T)`, the Tate–Nakayama isomorphism `H¹(Γ, T(K)) ≃ (Y_Γ)_tor` through its explicit
inverse: for a finite Galois extension `E/F` splitting `T` and a cocycle `c` representing the
fundamental class of `E/F`, the class of `λ ∈ Y` goes to the class of the cup product
`c ∪ λ`, the cochain `σ ↦ ∏_{a ∈ Γ_{E/F}} (σ a λ)(c(σ, a))`. This module packages that
description as a predicate, proves that the isomorphism exists for every local invariant of
`IsLocalInvariant` (`Rigid/Gerbe.lean`), is unique, and is natural in the torus.

## Contents

- `IsTateNakayamaMap inv T d`, for `d : TorusH1 F K T ≃* TorusClasses F K T`
  (`H¹(F, T)` as classes of locally constant cocycles, and `(Y_Γ)_tor` written
  multiplicatively): for every level `i` (an open normal subgroup `N = Gal(K/E)` of
  `Γ = Gal(K/F)` with an integer `n`) such that `N` fixes `Y`, every fundamental cocycle `c` of
  `i` with respect to `inv` (`IsFundamentalCocycle`, `Rigid/TateNakayama.lean`), every
  `ξ ∈ (Y_Γ)_tor` and every `λ ∈ Y` whose coinvariant class is `ξ`, there is a locally constant
  cocycle `z` with `z = tateNakayamaCochain i c λ` and `d⁻¹(ξ) = [z]` (`lcClass`).
- `exists_isTateNakayamaMap hinv T hT`: for a local invariant `inv` (`IsLocalInvariant F K inv`)
  and a torus `T`, some `d` satisfies `IsTateNakayamaMap inv T d`.
- `IsTateNakayamaMap.unique hinv hT hd hd'`: two such isomorphisms are equal.
- `torusH1Map_lcClass f z hz w hw h`: for a homomorphism `f : T → U`, the induced map
  `torusH1Map F K f` on `H¹` sends the class of a locally constant cocycle `z` to the class of a
  locally constant cocycle `w` with `w(σ) = f(z(σ))` for all `σ`.
- `IsTateNakayamaMap.natural hinv hT hU f hdT hdU ξ ξU λ h1 h2`: for a homomorphism of tori
  `f : T → U`, Tate–Nakayama isomorphisms `d_T`, `d_U`, and `λ ∈ X_*(T)` with class `ξ` such that
  `f ∘ λ` (`latticeMap f λ`) has class `ξ_U`, `f_*(d_T⁻¹(ξ)) = d_U⁻¹(ξ_U)`.

`d` is the Tate–Nakayama isomorphism itself; Kaletha's statements are about its inverse, which
`d.symm` gives. The predicate also fixes the sign convention, since it names the cochain
representing the image of each class.

## Proofs

`exists_isTateNakayamaMap`, by the two cases of `IsLocalInvariant`:
- nonarchimedean `F` (with the Library's invariant `GaloisCohomology.Local.invariant`): the local
  class map of `LocalDuality.torusDuality` (`exists_isTorusClassMap`) satisfies the explicit
  formula, by `IsTorusClassMap.tateNakayama` (module `Rigid/TorusTateNakayama/Nonarchimedean`);
- `F ≅ ℝ` or `F ≅ ℂ` (invariant `1/2` on nonzero classes): `exists_tateNakayama_of_archimedean`
  (module `Rigid/TorusTateNakayama/Archimedean`).

`IsTateNakayamaMap.unique`: choose an open normal subgroup `N` fixing `Y`
(`KottwitzFields.exists_level`) and a fundamental cocycle `c` of the level `(N, 1)`
(`exists_isFundamentalCocycle`, module `Rigid/TorusTateNakayama/FundamentalCocycle`). Every
`ξ` is the class of some `λ` (`Coinvariants.mk_surjective`); both `d⁻¹(ξ)` and `d'⁻¹(ξ)` are
the class of a cocycle equal to `tateNakayamaCochain (N, 1) c λ`, so they agree. Hence
`d⁻¹ = d'⁻¹` and `d = d'`.

`torusH1Map_lcClass`: `torusH1Map` applies `f` to a representing cocycle
(`mapContinuousH1Hom`); the cocycle `σ ↦ f(z(σ))` and `w` are cohomologous via the element `1`.

`IsTateNakayamaMap.natural`: choose open normal subgroups `N`, `M` fixing `X_*(T)` and `X_*(U)`
(`KottwitzFields.exists_level`); their intersection fixes both (`SplitsAt.mono`). Take a
fundamental cocycle `c` of the level `(N ∩ M, 1)`. By the predicate for `d_T` and `d_U`,
`d_T⁻¹(ξ)` is the class of a cocycle `z = c ∪ λ` and `d_U⁻¹(ξ_U)` the class of a cocycle
`w = c ∪ (f ∘ λ)`. By `torusH1Map_lcClass` it remains to see `w(σ) = f(z(σ))`:
`f` is a homomorphism on `K`-points (`map_prod`), `f(μ(x)) = (f ∘ μ)(x)` for a cocharacter `μ`
(`affinePointsTarget_cocharacterEval`), and `f ∘ (σ a λ) = σ a (f ∘ λ)`
(`latticeMap_torusAction`, module `Rigid/TorusLevelEvaluation`).
