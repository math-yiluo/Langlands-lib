# The invariant integral under a change of positive system

Module `Langlands.Representation.RealReductive.InvariantIntegralPositiveSystemTransfer`.

Let `R` have connected real points, `𝔥` a θ-stable Cartan subalgebra with Cartan subgroup `H`,
and `P`, `P'` two positive systems of roots. The transfer map
`rhoCoverTransferMap : R.rhoCover 𝔥 P' → R.rhoCover 𝔥 P`,
`(h, z) ↦ (h, z ∏_{α ∈ P \ P'} ξ_α(h))`, and the factor `ε_I ε_{RC}(h)`
(`imaginarySignature`, `realComplexSign`) relate the invariant integrals:
`F_f^{P'}(x) = ε_I ε_{RC}(h) F_f^P(x')` for `x = (h, z)` and its transfer `x'`
(`invariantIntegral_eq_mul_rhoCoverTransfer`, in `InvariantIntegralNormalizer`). This module
shows that the smoothness clauses of `InvariantIntegralRegularityStatement` pass through this
relation, so that they need to be proved for one positive system only.

## Main result

`RealReductiveGroup.invariantIntegral_smoothClauses_transfer`: for positive systems `P`, `P'`,
Iwasawa coordinates `d` and a measure `ν` on `H\⁰G`, the three clauses

- every Schwartz `f` has an `F_f^P` extending smoothly from the regular points to `H̃''`
  (`rhoCoverImaginaryRegularSet`),
- each Schwartz seminorm on `H̃''` of every such extension is bounded by a fixed finite sum of
  Schwartz seminorms of `f`,
- every Schwartz `f` has an `F_f^P` extending smoothly to `H̃_{In-reg}`
  (`rhoCoverNoncompactRegularSet`),

stated with the exact wording of the second, third and fifth conjuncts of
`InvariantIntegralRegularityStatement`, hold for `P'` when they hold for `P`. The constants
of the seminorm bounds are the same for both systems.

## Proof

*Regular sets.* The transfer does not change `h`. For a property of roots stable under
`α ↦ −α`, the conditions `ξ_α(h) ≠ 1` over the roots of `P` with that property are equivalent
to those over `P'`, since `ξ_{−α} = ξ_α⁻¹` (`forall_cartanRootCharacter_ne_one_iff`). Being a
root, an imaginary root, and a noncompact imaginary root are stable under negation; for the
last, complex conjugation `a ⊗ X ↦ ā ⊗ X` of `𝔤_ℂ` (`complexLieConj`) commutes with
`ad(1 ⊗ Y)`, maps the root space of an imaginary `α` onto that of `−α` and preserves `𝔭_ℂ`
(`IsNoncompactImaginaryCartanRoot.neg`). Hence the transfer maps the regular set, `H̃''` and
`H̃_{In-reg}` of `P'` into those of `P` (`rhoCoverTransferMap_mem_rhoCoverRegularSet` and its
two companions).

*Exponentials.* The lifted exponential curve `rhoCoverCurve` through `x` is
`Y ↦ x · rhoCoverExp Y` (`rhoCoverExtend_rhoCoverCurve`), and the transfer intertwines the
lifted exponentials of `P'` and `P` (`rhoCoverTransferMap_mul_rhoCoverExp`): with
`ξ_α(exp Y) = e^{α(Y)}` (`cartanRootCharacter_cartanZeroExp`) this is the identity
`ρ_{P'} + ∑_{α ∈ P \ P'} α = ρ_P` (`rhoFunctional_add_sum_sdiff`). Transferring from `P'` to
`P` and back is the identity (`rhoCoverTransferMap_rhoCoverTransferMap`, from the cocycle
`prod_sdiff_mul_prod_sdiff`).

*The factor.* `ε_{RC}(h exp Y) = ε_{RC}(h)` for every `Y ∈ 𝔥 ∩ ⁰𝔤`: for a real root `α` the
number `e^{α(Y)}` is positive, so the sign of `Re ξ_α` does not change
(`realComplexSign_mul_cartanZeroExpToSubgroup`). The factor `ε_I ε_{RC}(h)` has absolute
value one, since `ξ_α(h)` is real and nonzero for a real root
(`norm_imaginarySignature_mul_realComplexSign`).

*Derivatives.* For a function `c` on `H` invariant under `exp(𝔥 ∩ ⁰𝔤)` and `F` on the ρ-cover of
`P`, the function `x ↦ c(h) F(x')` has the derivatives `∂(u)` of `F` transferred and multiplied
by `c(h)` (`rhoCoverDerivative_transfer`, `rhoCoverIteratedDerivative_transfer`); it is smooth
along the lifted exponential at `x` when `F` is at `x'` (`isRhoCoverSmoothOn_transfer`); and
when `|c| = 1` its seminorm on a set `U'` is at most that of `F` on a set containing the
transfer of `U'` (`rhoCoverSchwartzSeminorm_transfer_le`), the weights `(1 + σ(h))^r` being
equal.

*Clauses.* A smooth extension `E` of `F_f^P` gives the extension `x ↦ ε_I ε_{RC}(h) E(x')` of
`F_f^{P'}` (`exists_isRhoCoverSmoothOn_transfer`). For the bounds, an extension `E` of
`F_f^{P'}` gives the extension `E_P(y) = ε_I' ε_{RC}'(h) E(y'')` of `F_f^P`, with the factor
and transfer of the pair `(P', P)`; `E` is recovered as `x ↦ (ε_I' ε_{RC}'(h))⁻¹ E_P(x')`, so
its seminorm is at most that of `E_P`, which the bound for `P` controls
(`rhoCoverSchwartzSeminorm_le_transfer`).

## Auxiliary results

- `norm_coe_sign_eq_one`: the sign of a nonzero real number has absolute value one.
- `complexLieConj` with `complexLieConj_tmul`, `complexLieConj_smul`,
  `complexLieConj_complexLieConj`, `complexLieConj_lie`, `complexLieConj_mem_cartanRootSpace_neg`,
  `complexLieConj_mem_span_pSpace`.
- `IsCartanPositiveSystem.isCartanRoot_neg`, `IsImaginaryCartanRoot.neg`.
- `rhoCoverExtend_rhoCoverTransfer`: the extension by zero at the transferred coordinates.
- `signFactor_mul_cartanZeroExpToSubgroup`: the invariance of `ε_I ε_{RC}`.
