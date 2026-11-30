# The factors of the c-family as standard integrals on the Levi of `θ_s`

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après
Harish-Chandra* (2003), V.1 (printed pp. 288–289, PDF pp. 54–55), the
operators `c_{P'|P}(s, ω)` map between induced representations. They are
built from left translation, the two standard intertwining operators
`J_{P_s|s·P}(sω)` (on vectors) and `J_{P̃_s|s·P}(sω̌)` (on smooth dual
vectors), and the scalar `γ(G|M')⁻¹`. The scalar coefficients of the weak
expansion that V.1.1 (2)–(4) (printed pp. 290–292) shows to be equal to one
are computed from these operators in the proof of V.1.1.

The module `RationalWeakExpansionCFamily` writes the standard integral
attached to an outer cocharacter `α` (`α = ζ'` gives `P_s`, `α = -ζ'` gives
`P̃_s`) as `factorIntertwiner`, with source `s·P` and target `P(ψ_α)`. That
factor acts on representations of the Levi of the auxiliary cocharacter
`ψ_α`, the conjugate `conjugateRep … (A ⊗ z)` of a twist of a representation
`A` of `M_I(F)`.

`ψ_α` and `θ_s` (the cocharacter of `s·P`) have the same centralizer
(`centralizer_auxiliary`), so their Levi subgroups are literally equal
(`thetaLevi_eq_auxiliaryLevi`). The module `RationalWeakExpansionJointDomainProof`
moves the convergence of the factors to the Levi of `θ_s`, with the conjugate
`thetaConjugateRep A` and the transported parameter
`thetaCharacterTransport z`. This module moves the integrals themselves to
that base. It also proves the composition formula IV.1 (12) (printed p. 283,
PDF p. 49) for the triple `P_s, s·P, P̃_s` in that base.

## Setting

`F` is a nonarchimedean local field and `G` a connected reductive group over
`F` (`hG`) with a maximal split torus `i : T → G` (`hi`) and a generic
cocharacter `ν` (`hν`) fixing the positive system. `I` and `I'` are sets of
simple roots, with standard Levi subgroups `M_I` and `M_{I'}`; `ζ` is a
standard cocharacter for `I` (`hζ`); `n` is a point of the normalizer of the
torus representing `s`, with `n M_I n⁻¹ ≤ M_{I'}` (`hn`); `θ_s` is the
conjugated cocharacter `n·ζ`, so `s·P = P(θ_s)`. In the `Factor` section,
`α` is a cocharacter whose centralizer is the standard Levi `M_{I'}` (`hα`);
the auxiliary cocharacter `ψ_α` is built from `α` and `θ_s`. `K` is a compact
open subgroup of `G(F)` (`K` open, `hK : IsCompact K`).

**Measures.** Every standard integral here is a full-source integral over
`(U ∩ U') \ U'` at the compact open subgroup `K`: the quotient measure
`pairQuotientMeasure K hK` is the measure compatible with the Haar measure
`radicalHaar … K hK` on the target radical `U'` and the Haar measure
`pairIntersectionHaar K hK` on `U ∩ U'`, each of which gives mass one to the
part of the group lying in `K`. The factor `factorIntertwiner` and the pair
integral `pairFamily` use these same measures.

**Convergence.** The full domain of a standard integral is the condition
`domain … = ⊤` of `StandardIntertwiningIntegral`: for every section `f` and
every `g ∈ G(F)`, the integrand `u' ↦ f(u' g)` is absolutely integrable
against every smooth dual vector, with a representing vector in the original
inducing space.

## Definitions

- `thetaFactorLinearMap A z` is the identity of the space of `A`, as a linear
  map from `conjugateRep … (A ⊗ z)` (a representation of the Levi of `ψ_α`) to
  the twist of `thetaConjugateRep A` by the transported parameter (a
  representation of the Levi of `θ_s`). Both carriers are the space of `A`.
  The map is named so that statements and proofs can refer to it directly
  rather than to an identity map between two different representation
  structures.

## Results

- `StandardIntertwining.fullSourceIntertwiner_eval_of_levi_eq` (general, for
  a locally compact Hausdorff nonarchimedean group `H`): let a parabolic `P`
  and a parabolic `P'` each have two semidirect decompositions with the same
  radicals `U`, `U'` (`U`, `U'` closed) and literally equal closed Levi
  subgroups `M₀ = M₁`. Fix one system of measures used by both integrals: a
  regular right-invariant Haar measure `μU'` on `U'`, a regular
  right-invariant Haar measure `μI` on `U ∩ U'`, and a quotient measure `qν`
  on `(U ∩ U') \ U'` that is Weil-compatible with them (`hqν`). Let the
  squared-modulus compatibilities `hsq₀`, `hsq₁` of the two pairs of
  decompositions hold. Let `e : A₀ → A₁` be a linear map between smooth
  representations of `M₀` and `M₁` that intertwines the two actions along the
  equality, and let both full-source standard integrals (with these same
  measures) converge on the whole source (`hfull₀`, `hfull₁`). Then two source
  functions `f₀, f₁` with `e ∘ f₀ = f₁` have outputs
  `fullSourceIntertwiner … f₀` and `fullSourceIntertwiner … f₁` with the same
  relation, at every point of `H`.
- `thetaCharacterTransport_mem_pairFullDomainRegion`: if the factor of the
  c-family converges at the conjugate of `A ⊗ z` (`FactorConverges`, at `K`),
  then the transported parameter lies in the full domain of the standard
  integral from `P(θ_s)` to `P(ψ_α)` on `thetaConjugateRep A`
  (`pairFullDomainRegion`, at the same `K`).
- `thetaFactorLinearMap_apply`: `thetaFactorLinearMap A z v = v`.
- `thetaFactorLinearMap_intertwines`: `thetaFactorLinearMap A z` intertwines
  the action of the Levi of `ψ_α` on `conjugateRep … (A ⊗ z)` with the action
  of the equal Levi of `θ_s` on the twisted `thetaConjugateRep A`.
- `factorIntertwiner_eval_eq_pairFamily`: assume the factor converges at the
  conjugate of `A ⊗ z` (`hB`). The factor `factorIntertwiner` takes the
  central split torus character result `hCST`
  (`CentralSplitTorusCharacterStatement`), which supplies its squared-modulus
  compatibility; the pair integral `pairFamily θ_s … θ_s → ψ_α` on
  `thetaConjugateRep A` at the transported parameter takes an explicit
  squared-modulus compatibility `hδ`. Both integrals are normalized at the
  same `K` as described above. Then for source functions `f₀, f₁` whose
  values agree through `thetaFactorLinearMap`, the outputs agree through
  `thetaFactorLinearMap` at every point of `G(F)`.
- `thetaPairFamily_comp` (Waldspurger IV.1 (12) for `P_s, s·P, P̃_s`): let
  `ζ'` be a standard cocharacter for `I'` (`hζ'`), and let `ψ₊ = ψ_{ζ'}` and
  `ψ₋ = ψ_{-ζ'}`, so that `P_s = P(ψ₊)`, `s·P = P(θ_s)` and `P̃_s = P(ψ₋)`,
  all with the common Levi `Z_G(θ_s)`. Assume `G` smooth over `F`. Let the
  compact open subgroup `K` satisfy `SplitsAlong K ψ₊ θ_s` and
  `SplitsAlong K θ_s ψ₋`, and let the three squared-modulus compatibilities
  `hδ₁₀`, `hδ₂₁`, `hδ₂₀` hold. Then for every smooth representation `A` of
  `Z_G(θ_s)(F)`, every unramified parameter `z` in the full domains of the
  three standard integrals and every section `f` of the `P_s`-normalized
  induction,

  `J_{P̃_s|P_s}(z) f = J_{P̃_s|s·P}(z) (J_{s·P|P_s}(z) f)`

  for the pair integrals `pairFamily`, all normalized at `K`. The splitting
  conditions are hypotheses of the theorem.

## Proofs

`fullSourceIntertwiner_eval_of_levi_eq`: after substituting the equality of
the Levi subgroups, `e` is an intertwining map `T`. The hypothesis on
`f₀, f₁` says `f₁` is the induced map of `T` applied to `f₀`. The naturality of
the full-source integral (`fullSourceIntertwiner_natural`, for the common
measures `qν`, `μU'`, `μI`) gives the conclusion.

`thetaCharacterTransport_mem_pairFullDomainRegion`: `factorConverges_iff`
turns the convergence of the factor into the full domain of the standard
integral on the twisted `thetaConjugateRep A`. `domain_eq_top_iff_equiv`,
applied with `thetaConjugateTwistEquiv`, rewrites that as membership in the
pair domain.

`thetaFactorLinearMap_intertwines`: both actions are a scalar times the action
of `A` at a point of `M_I(F)`. The point is `conjugationEquiv n m` on one side
and the inverse of `thetaLeviConjugation` at `m` on the other; they are equal
as elements of `G(F)`. The scalars agree by
`parameterTransport_thetaCharacterTransport`.

`factorIntertwiner_eval_eq_pairFamily` is the general lemma applied to the two
decompositions of `P(θ_s)` and of `P(ψ_α)`, with `e = thetaFactorLinearMap A z`.
The factor and the pair integral unfold, by definition, to
`fullSourceIntertwiner` with the same quotient measure `pairQuotientMeasure`
and Haar measures `radicalHaar` and `pairIntersectionHaar` at `K`. The factor's
squared-modulus proof is `squaredModulus_of_centralSplitTorusCharacter` applied
to `hCST`; the pair integral's is `hδ`.

`thetaPairFamily_comp` is `conditionalDynamicCommonLeviComposition` for the
triple `(ψ₊, θ_s, ψ₋)` with base cocharacter `θ_s`. Its structural premise
is `distanceAdditiveRadicalFactorization`. The distance condition
`IsDistanceAdditive ψ₊ θ_s ψ₋` is `isDistanceAdditive_auxiliary` for the outer
cocharacter `ζ'` and the inner cocharacter `θ_s`. The centralizers of `ψ₊` and
`ψ₋` equal that of `θ_s` by `centralizer_auxiliary` with `outerCentralizer_pos`
and `outerCentralizer_neg`.
