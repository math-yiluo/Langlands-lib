# Local gamma orders of automorphic pairs from supercuspidal supports

Let `D` be an `AutomorphicTwistSetup` over a number field `F`: two global
cuspidal realizations `P`, `P'` with contragredient partners, used to form
the Rankin–Selberg pair. Let `χ` be a Hecke character of `F`, and `v` a finite
place of residue characteristic `p`. Let `K` be a p-adic field identified
with the completion at `v` by `α`. Let `ρA` and `ρB` be smooth
representations of `GL_{r+1}(K)` and `GL_{t+1}(K)` equivalent to the
pullbacks along `α` of the local components at `v` of the twist of `P` by
`χ ∘ det` and of `P'`. Suppose `ρA` and `ρB` have supercuspidal supports
`sA`, `sB` consisting of unitarizable classes.

The theorem
`AutomorphicTwistSetup.meromorphicOrderAt_zero_eq_supportCount` states that
the order at `s = 0` of the local gamma factor `(D.localFactors χ (.inr v)).gamma`
is the number of pairs `(x, y) ∈ sA × sB` with `x = y^∨`, counted with
multiplicity.

## Proof

After substituting the prime, the completion at `v` is the p-adic field
`padicField v`. The finite pair factor choice `D.twistedChoice χ` gives at
`v` an additive character, a self-dual Haar measure, epsilon data, and an
L-polynomial and a dual L-polynomial. The rational gamma expression `G` in
these data is a symmetric Rankin–Selberg gamma factor of the two local
components (`FinitePairFactorChoice.isPadicSymmetricGammaFactor`). This uses
that the twist of the contragredient partner by `χ⁻¹ ∘ det` is a
contragredient partner of the twist
(`OperatorRealization.IsContragredientOf.heckeDeterminantTwist_inv`).
`supportPairGammaOrder_fieldEquiv` (module `SupportPairGammaOrder`) computes
the order at `0` of the spectral function of `G` as the support count. The
local gamma factor of the setup agrees with this spectral function near
`0` (`rationalSpectralValue_eventuallyEq_polynomialGammaExpression`, using
that the dual L-polynomial is nonzero), so the two orders agree.
