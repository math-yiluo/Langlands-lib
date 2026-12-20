# Statement: Arthur's and Kottwitz–Shelstad's determinants `det(w − 1)`

Module `Langlands.Stabilization.Conventions.LeviDeterminantStatement`, over the definitions of
`Langlands.Stabilization.Conventions.LeviDeterminant`. This file states the comparison and
does not prove it.

Sources: Arthur, *The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §3.1, p. 126 (the space `a_M^G` and the coefficient
`|det(w − 1)_{a_M^G}|⁻¹` of the twisted discrete part (3.1.1)), and §3.2, p. 136 ((3.2.5) and
the remark comparing with Kottwitz–Shelstad, *Foundations of twisted endoscopy*, pp. 74 and
115).

## The statement

`ArthurKSDeterminantStatement`: for every finite-dimensional real vector space `V`, every
`S : TwistedLeviSpaces V` and every linear map `w` of `V` with `S.IsWeylAction w`:

1. `S.arthurRelative = S.relative ⊔ S.thetaRelative`, that is,
   `a_M^G = a_M^{G⁰} + a_{G⁰}^G`;
2. `S.relative` and `S.thetaRelative` are disjoint, so the sum in 1 is direct;
3. `w − 1` maps `a_M^G` into itself;
4. `w − 1` maps `a_{G⁰}^G` into itself;
5. for the restrictions of `w − 1` to `a_M^G`, `a_M^{G⁰}` and `a_{G⁰}^G`, and of
   `Ad(θ) − 1` to its own image in `a_{G⁰}`,
   `det(w − 1)_{a_M^G} = det(w − 1)_{a_M^{G⁰}} · det(w − 1)_{a_{G⁰}^G}` and
   `det(w − 1)_{a_{G⁰}^G} = det(Ad(θ) − 1)_{a_{G⁰}^G}`.

The restrictions in 5 take the invariance proofs as hypotheses `h₁`–`h₄`. The statement
quantifies over these proofs; by proof irrelevance the restricted maps do not depend on them.

## Meaning for the two conventions

Taking absolute values, 5 gives
`|det(w − 1)_{a_M^G}|⁻¹ = |det(w − 1)_{a_M^{G⁰}}|⁻¹ · |det(Ad(θ) − 1)_{a_{G⁰}^G}|⁻¹`. The left
side is Arthur's coefficient in (3.1.1); the first factor on the right is the coefficient with
the determinant taken on `a_M^{G⁰}`, as Arthur says the Haar measures of Kottwitz–Shelstad
require; the second factor is the right side of Arthur's (3.2.5), the factor `|π₀(κ_G)|⁻¹`
of (3.2.4) that has no counterpart in Kottwitz–Shelstad's formula on p. 115. This module does
not formalize `π₀(κ_G)` or the identity (3.2.5) itself. The statement makes no claim that these
determinants are nonzero; Arthur's sum runs over the `w` for which `det(w − 1)_{a_M^G} ≠ 0`.
