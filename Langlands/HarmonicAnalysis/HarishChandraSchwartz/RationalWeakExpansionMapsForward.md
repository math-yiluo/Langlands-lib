# The continued factor on the ordinary Jacquet module of the standard Levi

In the proof of Waldspurger's Proposition V.1.1 (assertion (1), printed p. 289), each Weyl index
`s` gives a map `v ↦ v_s` from the induced representation to the lower induced representation
`I^{M'}_{M'∩s·P}(sω)`: left translation `λ(s)` by a representative of `s`, the auxiliary standard
intertwiner `J_{P_s|s·P}(sω)`, and normalized restriction to `M'`, that is,
`v_s(m') = δ_{P'}(m')^{-1/2} (J_{P_s|s·P}(sω) λ(s) v)(m')` for `m'` in `M'`. Waldspurger notes
that it factors through the Jacquet module along `P' = M'U'` and so gives an `M'`-map out of that
Jacquet module. The source is Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003). This module constructs that map on
the ordinary normalized Jacquet module, the step of V.1.1 (1) that comes before the passage to
the weak Jacquet module.

In the Library the map on vectors is `cFactorOfMap … B J` and its descent by normalized first
adjointness is `cFactorJacquetHomOfMap … B J` (module `RationalWeakContinuedFactorJacquet`). The
factor `δ_{P(α)}(m')^{-1/2}` of the outer parabolic `P(α)` is applied by `factorRestriction`
(module `RationalWeakExpansionCFamily`), the value at `1` of the induction-in-stages comparison,
by `RealizedLeviStages.inductionInStagesIso_hom_eval`. For the standard cocharacters `α` of `I'`
used here, `P(α)` is `P'`. At a parameter `z` in the regular region of a continued pair `p`, the
auxiliary intertwiner is `cFactorContinuedIntertwiner … B p z hz` and the descent is
`cFactorContinuedJacquetHom`. The descent starts from the localized normalized Jacquet module
along the radical of the dynamic parabolic of `θ = i ∘ α` (the cocharacter `G_m → T` of `α`
followed by `i : T → G`). Its values lie in the lower induction of the conjugate of `B`, in the
realized-Levi model. This module moves the descent to the setting of the weak constant term:

1. the values go to the normalized induction from `M' ∩ nPn⁻¹` to `M'` of
   `SmoothRep.pullback eₛ⁻¹ B`, the pullback of `B` along the inverse of
   `eₛ = lowerLeviConjugation`, through the change of model `StageChange(B)` =
   `normalizedInductionEquivOfEquiv (decomposition χs) … (restrictedConjugateEquiv … B)`;
2. the source becomes the ordinary normalized Jacquet module
   `Jacquet.normalizedActionOfModulus ρ U'(F) M'(F) … (standardRadicalModulus …)` of a smooth
   representation `ρ` of `G(F)` identified with the induced representation of the twist `B_z`;
3. the group acting becomes the standard Levi `M'(F) ⊂ G(F)`.

The setting is that of `RationalWeakContinuedFactorJacquet`: a connected reductive `G` over a
nonarchimedean local field, a maximal split torus `i`, a generic cocharacter `ν`, simple-root
sets `I` and `I'`, a standard cocharacter `ζ` of `I`, a normalizer point `n` with
`n M_I n⁻¹ ⊂ M_{I'}`, and a cocharacter `α` whose centralizer is `M_{I'}`. The module adds the
hypothesis `hα'` that `α` is a standard cocharacter of `I'`.

## General lemmas

- `intertwiningPullbackOfEq hfg S`: an intertwiner `S : ρ → σ` of representations of `Γ` is an
  intertwiner `ρ ∘ f → σ ∘ g` for two homomorphisms `f g : H →* Γ` that agree at every point.
  `intertwiningPullbackCompOfEq` is the same with `f` a composite `k₁ ∘ k₂`.
- `intertwiningCompOfApply f g c …`: the composite `g ∘ c ∘ f` of two intertwiners through a map
  `c` between the codomain of `f` and the domain of `g` that is additive, homogeneous and
  equivariant. It is used with `c` the identity of a carrier that carries two definitionally
  equal module structures.

All three have `_apply` lemmas that hold by `rfl`.

## The two identifications of `M'(F)`

`pointEquiv_symm_subgroupCongr_standardLevi`: a point of `M'(F) = standardLeviPoints i ν I'` can
be moved into the rational points of the Levi scheme of `I'` in two ways. One goes through the
dynamic Levi of `θ` (`MulEquiv.subgroupCongr` of `standardLeviPoints_eq_levi`, module
`RationalWeakExpansionMapsJacquet`) and then the inverse of the represented-subgroup
homeomorphism `RepresentedDynamicTransport.pointEquiv`. The other is the inverse of
`leviRationalPointHomeomorph i ν I'`. The lemma says the two agree. The proof applies
`pointEquiv` to both sides and compares the underlying points of `G(F)`.

## Descent in the lower inducing model

For a smooth representation `B` of `M_I(F)` and an intertwiner `J` of the two auxiliary
Levi-twisted induced representations of the conjugate of `B`:

- `stagedJacquetHomOfMap … B J` is `cFactorJacquetHomOfMap … B J` followed by `StageChange(B)`. It
  is an intertwiner from the normalized Jacquet module
  `(jacquetFunctor (decomposition θ) (radical_isClosed θ)).obj (Source.obj B)` into the lower
  normalized induction `(normalizedInductionFunctor (decomposition χs) …).obj
  (SmoothRep.pullback eₛ⁻¹ B)`, pulled back to the dynamic Levi of `θ` along the inverse of
  `pointEquiv`. The composite is formed with `intertwiningCompOfApply`.
- `stagedJacquetHomOfMap_mk`: on the class `Jacquet.Localization.mk … (radical θ) 1 v` it equals
  `cFactorOfMap … B J v`. This is `cFactorJacquetHomOfMap_mk`.
- `stagedJacquetHomOfMap_ne_zero`: it is nonzero if `cFactorJacquetHomOfMap … B J` is, because
  `StageChange(B)` is injective.

## The continued factor on the ordinary Jacquet module

Fix `K`, `hK`, `hPK`, `B`, a continued pair `p`, a parameter `z` with `par z` in the regular
region of `p`, a smooth representation `ρ` of `G(F)`, an equivalence
`E : ρ ≃ Source.obj (B_z)` of representations, where `B_z` is the twist of `B` by `z`, a smooth
representation `Y` of the rational points of the lower ambient group
`lowerAmbient i ν (rootSet i ν I')`, and
an intertwiner `S` from the lower normalized induction of `B_z ∘ eₛ⁻¹` to `Y`.

- `forwardJacquetStepOne`: the ordinary normalized Jacquet module of `ρ` along `U'(F)`, read in
  the dynamic model by `standardOrdinaryJacquetEquivDynamic` (module
  `RationalWeakExpansionMapsJacquet`), then mapped by the Jacquet functor applied to `E`.
- `continuedForwardJacquetMap … ρ E S`: an intertwiner of representations of `M'(F)` from the
  ordinary normalized Jacquet module of `ρ` along `U'(F)` to `Y` pulled back along the inverse of
  `leviRationalPointHomeomorph i ν I'`. It is `forwardJacquetStepOne`, then
  `stagedJacquetHomOfMap` for the twist `B_z` and the continued intertwiner
  `cFactorContinuedIntertwiner … B p z hz`, then `S`. The pullbacks match by
  `pointEquiv_symm_subgroupCongr_standardLevi`. The middle step is the descended continued
  factor `cFactorContinuedJacquetHom` followed by `StageChange(B_z)`.
- `continuedForwardJacquetMap_mk`: on the class `Jacquet.mk ρ U'(F) v` it equals
  `S (cFactorOfMap … B_z (cFactorContinuedIntertwiner … B p z hz) (E v))`. In Waldspurger's
  notation this is the class of `v` sent to `v_s`, read in `Y` through `S`.
- `continuedForwardJacquetMap_ne_zero`: if the carrier of `B` is nontrivial and `S` is injective,
  the map is nonzero. The proof combines `cFactorContinuedJacquetHom_ne_zero` (module
  `RationalWeakContinuedFactorNonvanishing`), `stagedJacquetHomOfMap_ne_zero`, the surjectivity
  of the localization quotient map, the equivalence `E`, and the formula
  `continuedForwardJacquetMap_mk`.

## Implementation notes

Every elaborated application of `cFactorJacquetHomOfMap` unfolds the Levi group scheme and
costs about three million heartbeats. The definitions and lemmas that apply it therefore raise
`maxHeartbeats` to a finite bound of four or eight million. The value formulas are proved by
`congrArg` and `Eq.trans` from `cFactorJacquetHomOfMap_mk` and
`standardOrdinaryJacquetEquivDynamic_mk`, without rewriting inside these terms.
