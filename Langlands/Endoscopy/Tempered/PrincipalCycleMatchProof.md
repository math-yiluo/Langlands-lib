# The principal block supplies the cycle Match hypotheses

`Langlands.Endoscopy.Tempered.principalCycleMatch` proves
`Langlands.Endoscopy.Tempered.PrincipalCycleMatchStatement`.

## Totality

`principalMatch_total`: if every test on `(D.gl x).glGroup.X` has a principal
transfer `h` (`(D.gl x).matching (D.gl x).principal φ h`), then for a test `f` on
the source group the pulled-back test `f ∘ α⁻¹` has a transfer `h`, and the
one-term combination with coefficient `1` witnesses
`PrincipalMatch D x α f (B.S.connectedValue (B.P x) (B.packet x) h)`.

## Assembly

Given `PrincipalBlockStatement` and `CycleExtensionStatement`:

1. `PrincipalBlockStatement`, applied to the lower-degree ECR1 hypothesis, the key
   `x` of the block degree `n` with tempered parameter, and the normalization data,
   gives the Whittaker-normalized extension `A`, its lift and Whittaker properties,
   and exactness of `PrincipalMatch D x α` for `twistedDistribution μ π ha A`.
2. Totality of `PrincipalMatch D x α` is `principalMatch_total`.
3. `CycleExtensionStatement` at `G = GL(n,E)`, `ρ = π`, `θ = glTwist σ n hσ`,
   `T = A` and the rotation `η` gives the cycle extension `A'` acting by rotation and
   `A` on the last factor; its `Match` clause, applied to the total and exact
   relation `PrincipalMatch D x α`, gives totality and exactness of
   `CycleMatch μ m (PrincipalMatch D x α)` for `twistedDistribution ν τ hτ A'`.

The Lean proof depends only on the standard axioms.
