# A fixed-dimension threshold for constant terms along dynamic parabolic subgroups

Module `Langlands.Representation.Jacquet.DynamicFixedDimensionThreshold`, namespace
`Langlands.Jacquet`.

## Setting

`F` is a non-archimedean local field, `G` a smooth affine group scheme of finite type over `F`,
`χ : 𝔾_m → G` a cocharacter and `t ∈ F^×` a unit with `tⁿ → 0`. The data
`dynamicCasselmanPairingData χ t ht` are Casselman's pairing data for the dynamic parabolic
`P = P(χ)` with Levi `M = Z(χ)(F)` (`dynamicLeviPoints χ`) and radical `U = U(χ)(F)`; its good
compact open subgroups `K` are compact with Iwahori factorizations contracted by `χ(t)⁻¹` and
by `χ(t)`. `δ_U` is the modulus of `U` (`dynamicParabolicModulus χ`), `δ_U^{1/2}` its positive
square root as a complex number (`dynamicHalfModulus χ`), and `f_P` the constant term of a
function `f` on `G(F)` along the powers of `χ(t)` (`dynamicConstantTerm χ t f`): the unique
right-finite function on `M` with `δ_U(m χ(t)^r)^{-1/2} f(m χ(t)^r) = f_P(m χ(t)^r)` for all
sufficiently large `r`, when it exists (`HasDynamicConstantTerm χ t f`).

## What is proved

Let `ρ` be an admissible representation of `G(F)` on a complex vector space, `K` a good
compact open subgroup of the Casselman data of `P(χ)`, and `d` a natural number with
`dim V^K ≤ d`.

- `hasDynamicConstantTerm_coefficient`: every coefficient `x ↦ ℓ(ρ(x) v)` of `ρ` (any vector
  `v`, any smooth functional `ℓ`) has a constant term along the powers of `χ(t)`.
- `dynamicConstantTerm_coefficient_pow_of_finrank_le`: if `v ∈ V^K` and `ℓ` is `K`-fixed, then
  for `f(x) = ℓ(ρ(x) v)` and **every** `r ≥ d`,
  `δ_U(χ(t)^r)^{-1/2} f(χ(t)^r) = f_P(χ(t)^r)`.
- `dynamicConstantTerm_pow_of_mem_span_fixedCoefficients`: every `f` in the complex span of the
  coefficients `x ↦ ℓ(ρ(x) v)` with `v` and `ℓ` both `K`-fixed has a constant term along the
  powers of `χ(t)`, and the same identity holds for every `r ≥ d`.

The threshold `d` depends only on the bound for `dim V^K`: it is the same for every admissible
representation whose `K`-fixed vectors have dimension at most `d` and for every function in the
span. This is what makes the threshold uniform over a family of representations with a common
compact picture.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333 (literature id
`waldspurger-2003-plancherel`; PDF page = printed − 234). Proposition I.4.3 (printed p. 245)
gives, for fixed `v` and `ℓ`, some threshold `t` beyond which
`δ_P(m)^{-1/2} ⟨π(m)v, v̌⟩ = ⟨π_P(m) j_P(v), ǰ_{P̄}(v̌)⟩_P`. The results here are that
identity on the ray of powers of `χ(t)` for the dynamic parabolic `P(χ)`, with Waldspurger's
`δ_P` replaced by the radical modulus `δ_U` (the convention of `IsDynamicConstantTerm`) and the
unspecified threshold replaced by the explicit bound `d` for `dim V^K`. The explicit bound is
derived content: it comes from the module `FixedDimensionRayAsymptotics`, where the kernel of
the compressions on the finite-dimensional `V^K` stabilizes by step `dim V^K`.

## Proof

- `hasDynamicConstantTerm_coefficient`: the data `dynamicCasselmanPairingData` admit `ρ`
  (`dynamicCasselmanPairingData_admits`) and carry a stable pairing `b`
  (`exists_isStablePairing`). The coefficient constant term `D.coefficientConstantTerm ρ b δ_U ℓ v`
  lies in the coefficient space of an admissible representation of `M`
  (`IsStablePairing.exists_admissible_coefficientConstantTerm`, using the Iwahori contraction
  basis of `hasOppositeIwahoriContractionBasis_cocharPoint`), so it is finite under right
  translation by the central subgroup `⟨χ(t)⟩` (`isRightFinite_of_mem_coefficientFunctionSpace`,
  `dynamicCocharSubgroup_central`); it is a constant term along the powers of `χ(t)` by
  `isDynamicConstantTerm_coefficientConstantTerm`.
- `dynamicConstantTerm_coefficient_pow_of_finrank_le`: by uniqueness of right-finite constant
  terms (`dynamicConstantTerm_eq`), `f_P` is the coefficient constant term above. Since
  `D.g⁻¹ = χ(t)` (`dynamicCasselmanPairingData_g_inv`),
  `IsStablePairing.normalized_pow_asymptotics_of_finrank_le` gives
  `f(χ(t)^r) = δ_U(χ(t)^r)^{1/2} f_P(χ(t)^r)` for `r ≥ d`; multiply by
  `δ_U(χ(t)^r)^{-1/2}`, which is nonzero (`dynamicHalfModulus_ne_zero`).
- `dynamicConstantTerm_pow_of_mem_span_fixedCoefficients`: induction on the span
  (`Submodule.span_induction`) for the conjunction of `HasDynamicConstantTerm` and the identity
  for all `r ≥ d`. Generators use the two previous theorems; `0` uses
  `isDynamicConstantTerm_zero`; sums and scalar multiples use `IsDynamicConstantTerm.add`,
  `IsDynamicConstantTerm.smul`, the right-finiteness of sums and scalar multiples, and the
  linearity lemmas `dynamicConstantTerm_add` and `dynamicConstantTerm_smul`.

## Use

The module `RationalSemistandardWavePacketOppositeThresholdProof` applies
`dynamicConstantTerm_pow_of_mem_span_fixedCoefficients` to the cocharacter `χ⁻¹` of an opposite
parabolic and to the induced representations of a unitary orbit, which share one compact
picture.
