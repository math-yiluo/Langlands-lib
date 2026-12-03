# The dual vector of a test functional of the positive c-integral

The operator `c_{P'|P}(s, ω)` of V.1 combines the auxiliary integrals
`J_{P_s|s·P}` on `ⁿB` and `J_{P̃_s|s·P}` on `ⁿ(B^∨)`
(module `RationalWeakExpansionCFamily`). This module builds, for a compact open subgroup `Q` and
a smooth functional `x̌`, a section `ǔ` of the compact picture of `Ind_P^G(B^∨)` (the auxiliary
dual vector) that represents the linear form `s ↦ x̌((J (Lc₊ s))(1))` on the sections `s` that
are right invariant under `Q ∩ K`, up to the mass of a test support. Here `Lc₊` is the positive
compact translation (`cFactorCompactTranslation`) and `J` is the compact form (`compactFamily`)
of `J_{P_s|s·P}`. To construct `ǔ`, apply the reverse integral `J_{s·P|P_s}` to the test vector
of `P_s` on `Q` with value `dualConjugateLinearEquiv … B x̌` at `1` in the negative base. Then
apply the compact chart and the inverse compact translation. When `n ∈ K`, the section `ǔ` is
right invariant under `Q ∩ K`, as is the compact pairing with `ǔ`.

## Source

Waldspurger, *La formule de Plancherel pour les groupes p-adiques d'après Harish-Chandra*
(2003), `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

- V.1, printed pp. 288–289 (one-based PDF pp. 54–55): the display defining `c_{P'|P}(s, ω)`
  applies `J_{P_s|s·P}(sω)` to `λ(s)v` and `J_{P̃_s|s·P}(sω̌)` to `λ(s)v̌`.
- IV.1 (11), printed p. 283 (one-based PDF p. 49): the adjunction
  `⟨J_{P'|P}(π) f, f̌'⟩ = ⟨f, J_{P|P'}(π̌) f̌'⟩`.
- V.1.1 (4), printed p. 292 (one-based PDF p. 58), uses the induced pairing with a dual
  section supported in `P'(Ū' ∩ K)`.

The section `ǔ` and the statements below are derived constructions for the proof of V.1.1 (4).
The source does not state them separately.

## Setting

The c-family setting of `RationalWeakExpansionFactorBaseChange`: `F` is a nonarchimedean local
field, `G` a connected reductive group over `F` (`hG`) with maximal split torus `i : T → G`
(`hi`) and generic cocharacter `ν` (`hν`); `I`, `I'` are sets of simple roots, `ζ`, `ζ'`
standard cocharacters for `I`, `I'` (`hζ`, `hζ'`), and `n` a point of the normalizer with
`n M_I n⁻¹ ≤ M_{I'}` (`hn`). Write `θ_s = n·ζ`, `s·P = P(θ_s)`, `ψ₊ = aux(ζ', θ_s)`,
`P_s = P(ψ₊)` and `ψ₋ = aux(-ζ', θ_s)`. `B` is a smooth representation of `M_I(F)`,
`ⁿB = conjugateRep … ζ' … B` a representation of `levi ψ₊`, and
`ⁿ(B^∨) = conjugateRep … (-ζ') … B.contragredient` one of `levi ψ₋`. For an unramified
character `z` of `M_I(F)`, `par₊ z` and `par₋ z` are its transports to the parameter schemes of
`ψ₊` and `ψ₋`. `dualConjugateLinearEquiv B : (ⁿB)^∨ ≃ ⁿ(B^∨)` is the identity on smooth
functionals of `B`.

In addition:

- `K` is a compact open subgroup of `G(F)` (`hK`) such that `(P_∅, K)` is an Iwasawa pair
  (`hPK`); it fixes the compact pictures and the Haar measures of the integrals.
- `hδ₁` is the squared-modulus identity of the pair `(P(ψ₊), P(θ_s))` in base `ψ₋`, and `h₁`
  says that `par₋ z⁻¹` lies in the full domain of convergence of the pair integral from
  `P(ψ₊)` to `P(θ_s)` on `ⁿ(B^∨)` in base `ψ₋`.
- `Q` is a compact open subgroup of `G(F)` (`hQ`), and `x̌` a smooth functional of `ⁿB` fixed by
  the points of `P(ψ₊) ∩ Q` for the inflated action of `(ⁿB)^∨ ⊗ (par₊ z)⁻¹` (`hx`).
- `Lc₊ B z` and `Lc₋ B^∨ z⁻¹` are the compact translations `cFactorCompactTranslation` of the
  positive factor (cocharacter `ζ'`) at `z` and of the negative factor (cocharacter `-ζ'`) at
  `z⁻¹`.

## Definitions

- `negativeBaseTestVector` is `sourceTestVector` of `P(ψ₊)` on `Q` with value
  `dualConjugateLinearEquiv … B x̌` at `1`, in the normalized induction of `ⁿ(B^∨) ⊗ par₋ z⁻¹`
  written in base `ψ₋`. The fixed-vector hypothesis comes from `hx` by
  `mem_fixedVectors_of_levi_eq` using `twistObject_apply_of_base_eq`.
- `negativeBaseReverseSection`: the compact picture (at `K`, for the induction from `s·P` in
  base `ψ₋`) of the pair integral `J_{s·P|P_s}` from `P(ψ₊)` to `P(θ_s)` at `par₋ z⁻¹`, applied
  to `negativeBaseTestVector`.
- `auxiliaryDualVector` (written `ǔ`): the compact-picture section of `Ind_P^G(B^∨)` whose
  compact translation `Lc₋ B^∨ z⁻¹ ǔ` is `negativeBaseReverseSection`. It is the image of that
  section under the inverse of the bijection `Lc₋ B^∨ z⁻¹`
  (`cFactorCompactTranslation_bijective`).

## Statements

- `auxiliaryDualVector_eval_translate`: if `n ∈ K`, then `ǔ(n⁻¹ k)` is the value of
  `negativeBaseReverseSection` at `k`, for every `k ∈ K`.
- `negativeBaseReverseSection_eval`: as linear functionals on `B`, the value of
  `negativeBaseReverseSection` at `k ∈ K` is the value at `k` of the pair integral from `P(ψ₊)`
  to `P(θ_s)` in base `ψ₊`, on `(ⁿB)^∨` at `(par₊ z)⁻¹`, of the test vector of `P(ψ₊)` on `Q`
  with value `x̌`. The hypotheses are the squared-modulus identity `hδ₀` and the full domain
  `h₀` of that integral.
- `cFactorCompactTranslation_eval_mul`: if `n ∈ K` and a compact-picture section `s` of
  `Ind_P^G(B)` is right invariant under a subgroup `Q'` of `K`, then so is `Lc₊ B w s`, for every
  unramified character `w`.
- `compactPictureDualPairing_auxiliaryDualVector`: let `n ∈ K` and `Q ≤ K`. Let `J` be the
  compact form (`compactFamily`) of the positive integral `J_{P_s|s·P}` from `P(θ_s)` to
  `P(ψ₊)` on `ⁿB` at `par₊ z`, which lies in its full domain (`hz`). Assume that the coefficient
  space of `ⁿB` is nonzero, that `(par₊ z)⁻¹` lies in the full domain of the reverse integral on `(ⁿB)^∨`
  (`h₀`), that the twist `ⁿB ⊗ par₊ z` is admissible (`hA`), and that its normalized inductions
  from `P(θ_s)` and from `P(ψ₊)` are irreducible (`hi₀`, `hi₁`); `hδ` and `hδ₀` are the
  squared-modulus identities of the two integrals. Then for every compact-picture section `s`
  of `Ind_P^G(B)` that is right invariant under `Q ∩ K`,

  `⟨s, ǔ⟩_K = μ_K((P(ψ₊) ∩ K)(Q ∩ K)) · x̌((J (Lc₊ B z s))(1))`,

  where `⟨·,·⟩_K = compactPictureDualPairing` and `μ_K = CompactInduction.measure K hK` is the
  Haar probability measure of `K`.
- `auxiliaryDualVector_eval_mul`: if `n ∈ K`, then `ǔ(k q) = ǔ(k)` for `k ∈ K` and `q ∈ Q ∩ K`.
- `compactPictureDualPairing_compactPictureAction_auxiliaryDualVector`: if `n ∈ K`, then
  `⟨R(q) s, ǔ⟩_K = ⟨s, ǔ⟩_K` for `q ∈ Q ∩ K` and every compact-picture section `s` of
  `Ind_P^G(B)`, where `R(q)` is right translation (`compactPictureAction`).

## Proofs

`auxiliaryDualVector_eval_translate`: `cFactorCompactTranslation_eval_of_mem` writes
`(Lc₋ B^∨ z⁻¹ ǔ)(k)` as `ǔ(n⁻¹ k)`, and `Lc₋ B^∨ z⁻¹ ǔ` is `negativeBaseReverseSection` by
definition of `ǔ`.

`negativeBaseReverseSection_eval`: `compactEquiv_eval` evaluates the compact picture at `k`.
`dualFactor_pairFamily_sourceTestVector_eval` compares the two pair integrals of the test
vectors in the bases `ψ₊` and `ψ₋` through `dualConjugateLinearEquiv B`, and
`dualConjugateLinearEquiv_val` says that this map does not change the functional.

`cFactorCompactTranslation_eval_mul`: for `n ∈ K` both sides are values of `s` at
`n⁻¹ k q` and `n⁻¹ k` (`cFactorCompactTranslation_eval_of_mem`), and `n⁻¹(k q) = (n⁻¹ k) q`.

`compactPictureDualPairing_auxiliaryDualVector`: let `f̌` be the compact picture of the test
vector of `P(ψ₊)` on `Q` with value `x̌` in base `ψ₊`, and `Ĵ` the compact form of the reverse
integral from `P(ψ₊)` to `P(θ_s)` on `(ⁿB)^∨` at `(par₊ z)⁻¹`. By the two evaluation statements
above and `compactFamily_eval`, `(Ĵ f̌)(k)` and `ǔ(n⁻¹ k)` are the same functional on `B` for
every `k ∈ K`. So `compactPictureDualPairing_cFactorCompactTranslation` gives
`⟨s, ǔ⟩_K = ⟨Lc₊ B z s, Ĵ f̌⟩_K`. The section `f̌` is a test section: it equals `x̌` on `Q ∩ K`
(`compactEquiv_sourceTestVector_eval_of_mem`) and vanishes off `(P(ψ₊) ∩ K)(Q ∩ K)`
(`compactEquiv_sourceTestVector_eval_eq_zero`, which uses `Q ≤ K`). The section
`J (Lc₊ B z s)` is right invariant under `Q ∩ K` by `cFactorCompactTranslation_eval_mul` and
`compactFamily_eval_mul_of_eval_mul`. Then `compactPictureDualPairing_compactFamily_test`
evaluates `⟨Lc₊ B z s, Ĵ f̌⟩_K` as stated.

`auxiliaryDualVector_eval_mul`: put `k₀ = n k ∈ K`. By `auxiliaryDualVector_eval_translate`,
`ǔ(k q)` and `ǔ(k)` are the values of `negativeBaseReverseSection` at `k₀ q` and `k₀`. These
are values of the pair integral of a test vector on `Q`, which is right invariant under `Q`
(`pairFamily_sourceTestVector_eval_mul`).

`compactPictureDualPairing_compactPictureAction_auxiliaryDualVector`: by
`auxiliaryDualVector_eval_mul`, `R(q) ǔ = ǔ`, and the compact pairing is invariant under right
translation of both sections by the same point of `K`
(`compactPictureDualPairing_compactPictureAction`).
