# Statement: the Levi spaces and determinants at the trivial twist

Module `Langlands.Stabilization.Conventions.TrivialTwistStatement`, over the definitions of
`Langlands.Stabilization.Conventions.LeviDeterminant` and
`Langlands.Stabilization.Conventions.LeviQuotient`, and the quotient determinant
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.quotientDet`. This file states the
specialization and does not prove it.

Sources: Arthur, *The endoscopic classification of representations*, 2013
(`arthur-2013-endoscopic-classification`), §3.1, pp. 124–126 (the coefficient
`|det(w − 1)_{a_M^G}|⁻¹` of (3.1.1) and the spaces `a_G`, `a_M^G`), and §3.2, p. 136 ((3.2.5));
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, 2016
(`moeglin-waldspurger-2016-twisted-stabilization-2`), X.5.1, pp. 1205–1206, and VI.6.2, p. 706
(`j(G̃) = |det(1 − θ)|_{𝔞_G/𝔞_{G̃}}|`).

## The statement

`TrivialTwistDeterminantStatement`: for every finite-dimensional real vector space `V` and
every `S : TwistedLeviSpaces V` with `S.theta = LinearEquiv.refl ℝ S.center`:

1. `S.fixedSpace = S.center`: `a_G = a_{G⁰}`;
2. `S.thetaRelative = ⊥`: `a_{G⁰}^G = 0`;
3. `S.arthurRelative = S.relative`: `a_M^G = a_M^{G⁰}`;
4. `det(Ad(θ) − 1 | a_{G⁰}/a_G) = 1`, the quotient being by the kernel of `Ad(θ) − 1`;
5. `det(Ad(θ) − 1)` restricted to its image is `1`;
6. for every `w` with `S.IsWeylAction w`, `det(w − 1)_{a_M^G} = det(w − 1)_{a_M^{G⁰}}`.

The restricted and induced maps take their invariance proofs as hypotheses. The statement
quantifies over these proofs; by proof irrelevance the maps do not depend on them.

## Meaning for the two conventions

At `θ = 1` the twisted group of Arthur is the ordinary group `G⁰`, and Mœglin–Waldspurger's
twisted space `G̃` is `G` itself. Items 1–3 say that the two Levi spaces of the twisted setting
become the ordinary `a_G` and `a_M^G`. By 4, Mœglin–Waldspurger's scalar `j(G̃)` of X.5.1 is
`1`; `|det(1 − θ)| = |det(θ − 1)|` on any space. By 5, the right side of Arthur's (3.2.5),
`|det(Ad(θ) − 1)_{a_{G⁰}^G}|⁻¹`, is `1`. In the trivial case a `w` with `S.IsWeylAction w`
fixes `a_{G⁰}` pointwise and preserves `a_M^{G⁰}`. By 6, Arthur's coefficient
`|det(w − 1)_{a_M^G}|⁻¹` is then the coefficient of the ordinary trace formula, with the
determinant on `a_M^{G⁰}`. With `ArthurKSDeterminantStatement` and
`ArthurMWDeterminantStatement` (modules `LeviDeterminantStatement` and
`LeviQuotientStatement` beside this one), all three determinant conventions agree at the
trivial twist.

The statement concerns only the determinants of these linear-algebra models. The other
constants and distributions at the trivial twist are treated elsewhere in the Library:

- `Langlands.Stabilization.Coefficient.ArthurKottwitzCoefficientStatement` (module
  `Langlands.Stabilization.Coefficient.Ordinary`) states, for a standard endoscopic datum with
  identity matrix twist and trivial cocycle, that the induced lattice twist is the identity,
  that `j = |π₀(κ_G)| = 1`, and that Mœglin–Waldspurger's `i(G, H)` equals Arthur's
  `ι(G, H)`.
- Orbital integrals: `Langlands.TraceFormula.orbitalIntegral` (module
  `Langlands.TraceFormula.TwistedOrbital`) is by definition `twistedOrbitalIntegral` at
  `θ = MonoidHom.id G`, and `twistedCentralizer_id` proves that the twisted centralizer at the
  identity is the ordinary centralizer.
- `Langlands.Endoscopy.TwistedSpace.ordinaryComparison` proves that, in the chart at `1` of
  the twisted space of the identity automorphism, the orbital integrals are the ordinary ones.
- `Langlands.TraceFormula.TwistedDiscrete.identityTwist` proves the twisted multiplicity
  formula at `θ = id`, `ω = 1`, and `Langlands.TraceFormula.TwistedDiscrete.canonicalIdentityTwist`
  proves that the canonical twist operator on `L²` is the identity when `θ` is the identity.
