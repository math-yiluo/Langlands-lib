# Changing the base cocharacter of a pair integral

The module `DynamicCommonLeviComposition` writes the standard integral from `P_G(ψ)` to
`P_G(ψ')` as `pairFamily χ K hK ψ hψ ψ' hψ' hδ A z`. Its coefficients are a smooth
representation `A` of the Levi subgroup `levi χ = Z_G(χ)(F)` of a *base* cocharacter `χ` whose
centralizer equals those of `ψ` and `ψ'` (`hψ`, `hψ'`), and its parameter `z` is an unramified
character of the parameter scheme of `χ`. The same pair of parabolics can be written in two
bases `χ₀` and `χ₁`. The Levi subgroups `levi χ₀` and `levi χ₁` are then equal as subgroups of
`G(F)`, but they are two different subtypes, with different parameter schemes. This module
shows that the two pair integrals agree along any linear map of the coefficients that
intertwines the two actions of the common Levi subgroup.

The last section applies this to the c-family of `RationalWeakExpansionCFamily`, and also
records the composition formula for the triple of its parabolics in the base of the negative
factor. The adjoint of
the positive factor (base `ψ₊`) is an integral on the smooth dual of `ⁿB`. The negative factor of
the c-family is written in base `ψ₋` on `ⁿ(B^∨)`, the conjugate of the smooth dual of `B`. The
section rewrites that adjoint integral in base `ψ₋` on `ⁿ(B^∨)`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- V.1, printed pp. 288–289 (one-based PDF pp. 54–55): `c_{P'|P}(s, ω)` combines
  `J_{P_s|s·P}(sω)` on vectors of `sω` with `J_{P̃_s|s·P}(sω̌)` on smooth functionals, which the
  source takes to be vectors of `sω̌`.
- IV.1 (11), printed p. 283 (one-based PDF p. 49): `⟨J_{P'|P}(π) f, f̌'⟩ = ⟨f, J_{P|P'}(π̌) f̌'⟩`.
  Applied to `J_{P_s|s·P}(sω)`, it produces the reverse integral `J_{s·P|P_s}` on the smooth dual
  of `sω`.

The source identifies the smooth dual `(sω)^∨` with `s(ω̌)` without comment: both consist of the
smooth linear functionals on the space of `ω`. In the Library the two sides are representations
of two subtypes (the Levi subgroups of `ψ₊ = aux(ζ', n·ζ)` and of `ψ₋ = aux(-ζ', n·ζ)`), and the
integrals on them are indexed by two parameter schemes. The statements below carry out that
identification for the integrals. They are derived lemmas and are not stated in the source.

## Setting

**Generic section** (`StandardIntertwining`). `H` is a locally compact nonarchimedean group
(`NonarchimedeanGroup`), and `P`, `M₀`, `M₁`, `U` are subgroups with two semidirect
decompositions `h₀ : P = M₀ ⋉ U` and `h₁ : P = M₁ ⋉ U` (`IsSemidirectDecomposition`), where
`h : M₀ = M₁` and `U` is closed (`hU`). `A₀` and `A₁` are smooth complex representations of `M₀`
and `M₁`, and `e : A₀ → A₁` is a linear map with
`e (A₀(m) v) = A₁(m) (e v)` for `m ∈ M₀` (`he`; on the right, `m` is read in `M₁` through `h`).
`leviInflatedInducingRepresentation h₀ hU A₀` is the action of `P` on `A₀` through the
projection to `M₀`, twisted by the square root of the modulus character of `U`
(`closedHalfCharacter`). `domain h₀ hU U' A₀ qν` is the space of sections on which the standard
integral over `(U ∩ U') \ U'` with quotient measure `qν` converges and is represented in `A₀`
(`StandardIntertwiningIntegral`). `sourceTestVector h₀ hU A₀ Q hQ v hv` is the section supported
on `P Q` whose value at `1` is `v`, for a compact open subgroup `Q` and a vector `v` fixed by
`P ∩ Q` (`StandardIntertwiningNonvanishing`).

**Base change** (`DynamicCommonLeviComposition`). `F` is a nonarchimedean local field, `G` an
affine group scheme over `F` that is locally of finite type, and `K` a compact open subgroup of
`G(F)` that fixes the Haar measures (`pairQuotientMeasure K hK`, `radicalHaar`,
`pairIntersectionHaar`). `χ₀`, `χ₁`, `ψ`, `ψ'` are cocharacters with
`Z_G(ψ) = Z_G(χ₀) = Z_G(χ₁)` and `Z_G(ψ') = Z_G(χ₀) = Z_G(χ₁)` (`hψ₀`, `hψ₁`, `hψ₀'`, `hψ₁'`).
`A₀`, `A₁` are smooth representations of `levi χ₀`, `levi χ₁` with a linear map `e` as above. The
parameters `z₀`, `z₁` of the two bases induce the same character of the common Levi subgroup:
`parameterTransport χ₀ z₀ m = parameterTransport χ₁ z₁ m` for every `m ∈ levi χ₀` (`hz`).
`hδ₀`, `hδ₁` are the squared-modulus identities that `pairFamily` takes as input.

**c-family** (`WeakExpansion`). The setting of `RationalWeakExpansionFactorParameterComparison`:
`G` connected reductive with maximal split torus `i : T → G` and generic cocharacter `ν`; `I`,
`I'` sets of simple roots; `ζ`, `ζ'` standard cocharacters for `I`, `I'`; `n` a point of the
normalizer with `n M_I n⁻¹ ≤ M_{I'}`; `θ_s = n·ζ`; `ψ₊ = aux(ζ', θ_s)` and
`ψ₋ = aux(-ζ', θ_s)`, which have the same centralizer as `θ_s` (`centralizer_auxiliary`). `B` is
a smooth representation of `M_I(F)`. `ⁿB = conjugateRep … ζ' … B` is a representation of
`levi ψ₊` and `ⁿ(B^∨) = conjugateRep … (-ζ') … B.contragredient` one of `levi ψ₋`. For an
unramified character `z` of `M_I(F)`, `par₊ z` and `par₋ z` are its transports to the parameter
schemes of `ψ₊` and `ψ₋` (`rationalUnramifiedCharacterTransport` of `factorParameterIso`).

## Definitions

- `dualConjugateLinearEquiv B : (ⁿB)^∨ ≃ ⁿ(B^∨)`: the identity on smooth functionals of `B`,
  built from `Plancherel.smoothDualPullbackEquiv`. Its domain is the smooth dual of `ⁿB` (a
  representation of `levi ψ₊`) and its codomain is `ⁿ(B^∨)` (a representation of `levi ψ₋`).
  The two carriers are the same space of functionals, and the map is named so that the
  statements can refer to it directly.

## Results

Generic section, with the setting above:

- `leviInflatedInducingRepresentation_apply_of_levi_eq`: `e` intertwines the two inflated
  actions of `P`.
- `mem_fixedVectors_of_levi_eq`: `e` maps vectors of `A₀` fixed by a subgroup `S ≤ P` (for the
  inflated action) to vectors of `A₁` fixed by `S`.
- `domain_eq_top_of_levi_eq`: if `e` is bijective and the standard integral for `A₀` converges on
  every section (`domain … = ⊤`), then so does the standard integral for `A₁` with the same
  quotient measure.
- `sourceTestVector_eval_of_levi_eq`: for `v` fixed by `P ∩ Q` (and `e v` fixed by `P ∩ Q`), the
  test vectors with values `v` and `e v` at `1` satisfy `e (f_v(g)) = f_{e v}(g)` for every
  `g ∈ H`.

Base change:

- `levi_eq_of_centralizer_eq`: `levi χ₀ = levi χ₁` when `χ₀` and `χ₁` have the centralizer of a
  common `ψ`.
- `twistObject_apply_of_base_eq`: under `hz`, `e` also intertwines the unramified twists
  `A₀ ⊗ z₀` and `A₁ ⊗ z₁` (`ActualCommonLeviTensor.twistObject`).
- `mem_pairFullDomainRegion_of_base_eq`: if `e` is bijective and `z₀` lies in the full domain of
  the pair integral from `P(ψ)` to `P(ψ')` on `A₀` in base `χ₀`, then `z₁` lies in the full
  domain of the pair integral between the same parabolics on `A₁` in base `χ₁`.
- `pairFamily_eval_of_base_eq`: for `z₀`, `z₁` in the two full domains with `hz`, sections `f₀`,
  `f₁` with `e (f₀ g) = f₁ g` for all `g` have pair integrals with
  `e ((J₀ f₀)(g)) = (J₁ f₁)(g)` for all `g`.
- `pairFamily_sourceTestVector_eval_of_base_eq`: the case where `f₀` is the test vector of
  `P(ψ)` on `Q` with value `x` at `1` and `f₁` the test vector with value `e x`.

c-family, for an unramified character `z` of `M_I(F)`:

- `dualConjugateLinearEquiv_val`: `dualConjugateLinearEquiv B ℓ` and `ℓ` are the same linear
  functional on `B`.
- `dualConjugateLinearEquiv_intertwines`: the map intertwines the actions of `m ∈ levi ψ₊` on
  `(ⁿB)^∨` and of the same point of `levi ψ₋` on `ⁿ(B^∨)`.
- `dualFactor_parameterTransport_eq`: `(par₊ z)⁻¹` and `par₋ z⁻¹` induce the same character of
  the common Levi subgroup.
- `dualFactor_mem_pairFullDomainRegion`: if the pair integral from `P(ψ₊)` to `P(θ_s)` on
  `(ⁿB)^∨` converges on every section at `(par₊ z)⁻¹` in base `ψ₊`, then the pair integral
  between the same parabolics on `ⁿ(B^∨)` converges on every section at `par₋ z⁻¹` in base `ψ₋`.
- `dualFactor_pairFamily_sourceTestVector_eval`: for a compact open subgroup `Q`, a functional
  `x̌` fixed by `P(ψ₊) ∩ Q` for the inflated action of `(ⁿB)^∨ ⊗ (par₊ z)⁻¹`, and every
  `g ∈ G(F)`, consider the test vectors of `P(ψ₊)` on `Q` with value `x̌` at `1`, one in each
  base. `dualConjugateLinearEquiv B` maps the value at `g` of the first pair integral to the
  value at `g` of the second; by `dualConjugateLinearEquiv_val` both values are the same
  functional on `B`. The hypotheses are the two full domains and the two squared-modulus
  identities.
- `negativeBase_pairFamily_comp` (Waldspurger IV.1 (12), printed p. 283, for the triple
  `P_s = P(ψ₊)`, `s·P = P(θ_s)`, `P̃_s = P(ψ₋)` written in base `ψ₋`): if `K` splits along
  `(ψ₊, θ_s)` and along `(θ_s, ψ₋)` (`CommonLeviSplitting.SplitsAlong`), the three
  squared-modulus identities hold, and a parameter `z` of the Levi of `ψ₋` lies in the full
  domains of the three pair integrals on a smooth representation `A` of that Levi, then
  `J_{P̃_s|P_s} f = J_{P̃_s|s·P} (J_{s·P|P_s} f)` for every section `f`.

## Proofs

- Inflated action: with `h` substituted, both sides are
  `δ^{1/2}(proj p) · A(proj p) v` with the same projection, and `e` is linear and commutes with
  `A(proj p)` by `he`.
- Fixed vectors: apply the previous statement to the fixed vector equation.
- Full domains: with `h` substituted, `e` and `he` form an equivalence of representations
  (`Representation.Equiv.mk`, `LinearEquiv.ofBijective`), and `domain_eq_top_of_equiv` transports
  full convergence along it.
- Test vectors: if `g = p k` with `p ∈ P`, `k ∈ Q`, both sides are the inflated actions of `p` on
  the values at `1` (`sourceTestVector_eval_mul`), which correspond by the first statement.
  Otherwise both test vectors vanish at `g` (`sourceTestVector_eval_eq_zero`).
- `levi_eq_of_centralizer_eq`: both Levi subgroups are the `F`-points of the same centralizer
  subgroup functor.
- Twists: the twisted action is the scalar `parameterTransport χ z m` times the action, and the two
  scalars agree by `hz`.
- `mem_pairFullDomainRegion_of_base_eq`: the full domain at `z` is full convergence of the
  standard integral for the twist `A ⊗ z`, so this is `domain_eq_top_of_levi_eq` applied to the
  twists.
- `pairFamily_eval_of_base_eq`: `pairFamily` at `z` is the full-source standard integral of the
  twist, with the same measures in both bases. The statement is
  `StandardIntertwining.fullSourceIntertwiner_eval_of_levi_eq` (module
  `RationalWeakExpansionThetaFactor`) applied to the twists.
- Test vectors in two bases: combine the previous statement with
  `sourceTestVector_eval_of_levi_eq` for the twists.
- `dualConjugateLinearEquiv_intertwines`: the action of `m` on `(ⁿB)^∨` sends `ℓ` to
  `v ↦ ℓ(B(c₊(m⁻¹)) v)`, and the action on `ⁿ(B^∨)` sends it to `v ↦ ℓ(B(c₋(m)⁻¹) v)`, where
  `c₊` and `c₋` are the conjugations `x ↦ n⁻¹ x n` from the two Levi subgroups to `M_I(F)`
  (`conjugationEquiv`). The points `c₊(m⁻¹)` and `c₋(m)⁻¹` of `M_I(F)` are equal, because their
  images in `G(F)` are both `n⁻¹ m⁻¹ n` (`conjugationEquiv_apply`).
- `dualFactor_parameterTransport_eq` is `factorParameterTransport_inv_apply_eq_of_coe` with
  `α = ζ'` and `α' = -ζ'`.
- `negativeBase_pairFamily_comp` is `conditionalDynamicCommonLeviComposition` (with
  `distanceAdditiveRadicalFactorization`) for the base `ψ₋` and the triple `(ψ₊, θ_s, ψ₋)`. That
  triple is distance additive by `isDistanceAdditive_auxiliary`.
- `dualFactor_mem_pairFullDomainRegion` and `dualFactor_pairFamily_sourceTestVector_eval` are
  `mem_pairFullDomainRegion_of_base_eq` and
  `pairFamily_sourceTestVector_eval_of_base_eq` with `χ₀ = ψ = ψ₊`, `χ₁ = ψ₋`, `ψ' = θ_s`,
  `e = dualConjugateLinearEquiv B`, and the previous two statements.
