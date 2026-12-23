# Full Weyl operators from an exchanged constituent

This module reconstructs the full orthogonal intertwiner of AGIKMS
(arXiv:2410.13504v3, §1.7 and Appendix A.6) for stable pairs when the
reflection carries an irreducible constituent $V$ of the special Levi
restriction onto its orthogonal complement. Assume `WeylReflection`
and transport of the split parts by the special representative $u$.
Write $\nu$ for a reflection-invariant twist and $\xi$ for the split
exponent on $V$. Only $\nu$ must be fixed. Let $\sigma$ denote the
zero-Levi action on $V$.

For either sign the full target uses the representation pulled back by
the inverse representative and the transported twist. The projected
target is a pair of independent charts. `target_space` and
`target_space_outer` identify it with the space given by the special
Weyl operator. The proof compares smooth covariance, using the action
on the transported summand and additivity of pullback on $\nu+\xi$.

`viaExchange` projects a full input to its $V$-valued charts, applies
an intertwiner of the independent chart models, then inverts the
projection for the target. Equivariance uses the input projection and
the fact that left translation commutes with right reflection. The
target projection recovers the chart operator exactly
(`viaExchange_project`). Hence a pointwise scalar relation between two
operators is equivalent to the corresponding relation on the charts,
by injectivity on the target and surjectivity on the source
(`viaExchange_scalar`). For varying operators and inputs at these
fixed twists, joint continuity of all iterated right derivatives of
the outputs is equivalent to the same condition on their projections
by `family_exchange` (`viaExchange_family`).

`exchangeLift` uses the diagonal lift of the special Weyl operator on
$\sigma$ at $\nu+\xi$. `exchangeLiftOuter` uses the lift with chart
swap on the reflected data, as required by $i(u)\epsilon$. In each case
the inverse target projection evaluates as `exchangeValues` with the
correcting action of $m^{-1}$ on the relevant summand. This follows by
substituting the full reflection action computed by `pull_reflection`
or `pull_reflection_outer`. When the special map realizes the integral
and the special quotient measure is invariant under the reflection
change of variables, `realizes_exchangeLift` and
`realizes_exchangeLiftOuter` give `IntegralAt` at every full group
element. They use the paired integral formulas with the quotient
measure pushed forward by `domainInc` or `domainOuter` respectively.
