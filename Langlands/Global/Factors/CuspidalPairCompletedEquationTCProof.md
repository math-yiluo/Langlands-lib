# Completion of the partial pair equation over totally complex fields

`Langlands.Global.cuspidalPairCompletedEquationTC` proves
`Langlands.Global.CuspidalPairCompletedEquationTCStatement.{u, uQ}`, the
completed equation of cuspidal pairs over a totally complex number field. The
theorem has the statement's exact type, with both universe parameters `u` and
`uQ`. For every nontrivial adelic additive character `ψ` trivial on the
rational diagonal, every finite set `S` of finite places that contains the four
exceptional sets and the finite ramification of `ψ`, every finite factor choice
`c` unramified outside `S`, and all archimedean additive components and
parameters, it gives `c.CompletedEquationHolds S L∞ L∞∨ ε∞`. Here `L∞`, `L∞∨`
and `ε∞` are built from the supplied archimedean parameters. The two
contragredient hypotheses are kept.
[Target statement](CuspidalPairFunctionalEquationTCStatement.md)

## Proof

The proof is the single term
`cuspidalPairPartialGammaTCReduction cuspidalPairPartialGammaEquationTC`.

- `cuspidalPairPartialGammaEquationTC` (module
  `Langlands.Global.Factors.CuspidalPairPartialGammaEquationTCProof`) proves
  `CuspidalPairPartialGammaEquationTCStatement.{u, uQ}`. This is the partial
  equation over totally complex fields. It gives a real `σ` and functions
  `Λ`, `Λd`, meromorphic on `ℂ`, with two conditional identities: for
  `Re(s) > σ`, if the partial Euler product over `v ∉ S` for the pair
  converges to `p`, then `Λ(s) = L∞(s) p`; and if the partial Euler product
  over `v ∉ S` for the contragredient pair converges to `pd`, then
  `Λd(s) = L∞∨(s) pd`. It does not assert that these products converge. Off
  a discrete set, `Λ(s)` is the product over `v ∈ S` of integral gamma
  factors, times `ε∞(s) Λd(1 - s)`.
  [Partial equation](CuspidalPairPartialGammaEquationTCProof.md)
- `cuspidalPairPartialGammaTCReduction` (module
  `Langlands.Global.Factors.CuspidalPairPartialGammaTCReduction`) proves that
  this partial equation implies `CuspidalPairCompletedEquationTCStatement`.
  [Reduction](CuspidalPairPartialGammaTCReduction.md)

The reduction works one field at a time, with the same data and hypotheses.

1. *Satake bounds.* `cuspidalSatakeBoundReduction`, applied to
   `Automorphic.OperatorRealization.irreducibleCentralCharacter`, gives
   `CuspidalSatakeBoundStatement`. This bounds the Satake parameters of each
   of the four presentations by a power of `q_v`.
2. *Restoring the factors at `S`.* The partial equation is applied with the
   additive components, the self-dual measures of `c`, and the rational gamma
   expressions of the chosen local factors of `c`. At each `v ∈ S`, the gamma
   expression is the symmetric `p`-adic gamma factor of the local components,
   by `FinitePairFactorChoice.isPadicSymmetricGammaFactor` and the two
   contragredient hypotheses.
   `FinitePairFactorChoice.continuationHolds_of_partialGamma` multiplies `Λ`
   and `Λd` by `∏_(v ∈ S) L_v` and `∏_(v ∈ S) L∨_v`. Outside `S`, the
   hypothesis `c.IsUnramifiedOutside S` identifies the partial Euler factors
   with the chosen ones. The local identity
   `FinitePairFactorChoice.eventually_finiteL_mul_gamma`,
   `L_v(s) γ_v(s) = ε_v(s) L∨_v(1 - s)` off a discrete set, turns the gamma
   factors at `S` into the finite epsilon factors. The result is
   `c.ContinuationHolds S L∞ L∞∨ ε∞`. Its product identities are still
   conditional: for `Re(s) > σ`, if the full finite Euler products of the
   chosen factors converge to `p` and `pd`, then `Λ(s) = L∞(s) p` and
   `Λd(s) = L∞∨(s) pd` for the new `Λ`, `Λd`.
3. *Convergence.* `FinitePairFactorChoice.completedEquationHolds_of_continuationHolds`
   removes this condition. On the half-plane
   `Re(s) > max(σ, max(A + B, Ad + Bd) + (r + 1)(t + 1) + 1)`, where `A`, `B`,
   `Ad`, `Bd` are the Satake bounds of step 1,
   `FinitePairFactorChoice.summable_of_hasSatakeBound` gives absolute
   summability of `‖L_v(s) - 1‖` and of `‖L∨_v(s) - 1‖` over the finite
   places. Absolute summability then gives `HasProd` witnesses `p`, `pd` for
   both full finite Euler products, and the conditional identities of step 2
   apply to them. The result is `c.CompletedEquationHolds S L∞ L∞∨ ε∞`.

The real-place clauses of the statement are kept verbatim. The real-place
additive components `aR` and parameters `dR`, `dR'`, `dRd`, `dRd'` are
functions on the subtype of real places, which is empty over a totally complex
field. Their pointwise hypotheses therefore hold vacuously, and the
real-place products in `L∞`, `L∞∨` and `ε∞` equal `1`.

## Provenance

- J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004),
  `cogdell-2004-analytic-theory-gln`, SHA-256
  `8117f145869274324b12344dc83fa3289e3bd27c515b8d0d4a0211cd64174944`.
  The completion follows the proof of Theorem 4.1, printed pp. 219–220
  (PDF pp. 222–223). There the partial L-function at the places of `S` is
  restored, and the local functional equations at `v ∈ S` are combined into
  `L(s, π × π') = ε(s, π × π') L(1 - s, π̃ × π̃')`.
- J. Getz and H. Hahn, *An Introduction to Automorphic Representations*
  (2024), `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
  The completed normalization follows the Euler product (11.23) and the
  epsilon product (11.24), printed p. 308 (PDF p. 319), and the functional
  equation (11.25) of Theorem 11.7.1, printed p. 309 (PDF p. 320).
