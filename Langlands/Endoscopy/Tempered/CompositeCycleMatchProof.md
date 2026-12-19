# The composite block supplies the cycle Match hypotheses

`Langlands.Endoscopy.Tempered.compositeCycleMatch` proves
`Langlands.Endoscopy.Tempered.CompositeCycleMatchStatement`. The module also
proves two auxiliary results.

## Cancelling the other local factors

`CompositeData.identity_of_productIdentity` derives `Q.Identity` from
`Q.ProductIdentity`. The product identity gives finitely many local form pairs
`P j` with `(P j).twisted = (P j).stable`, a test `x j` with
`(P j).stable (x j) ≠ 0` for each `j` (chosen at once), and, for every matching
pair `(f, hp, hm)`,

`Q.extendedTheta f · ∏_j (P j).twisted (x j) = Q.value hp hm · ∏_j (P j).stable (x j)`.

Replacing each twisted factor by the equal stable one, the common product is
nonzero (`Finset.prod_ne_zero_iff`) and cancels (`mul_right_cancel₀`). This is the
last step of the proof of Arthur's Lemma 6.6.3 (2013, p. 358), where the global
identity of Lemma 5.4.2 is localized at the given place.

## Totality

`compositeMatch_total`: if every test on `Q.glGroup.X` matches some finite sum of
tensors, then for `f` on the source group the pulled-back test `f ∘ α⁻¹` matches
some `(hp, hm)`, and the one-term combination with coefficient `1` witnesses
`CompositeMatch Q α f (Q.value hp hm)`.

## Assembly

Given `CompositeBlockStatement` and `CycleExtensionStatement`:

1. `Q.Identity` holds by the cancellation above.
2. `CompositeBlockStatement`, applied to `Q.Identity` and the normalization data,
   gives the Whittaker-normalized extension `A`, its lift and Whittaker properties,
   and exactness of `CompositeMatch Q α` for `twistedDistribution μ π ha A`.
3. Totality of `CompositeMatch Q α` is `compositeMatch_total`.
4. `CycleExtensionStatement` at `G = GL(n,E)`, `ρ = π`, `θ = glTwist σ n hσ`,
   `T = A` and the rotation `η` gives the cycle extension `A'` acting by rotation and
   `A` on the last factor; its `Match` clause, applied to the total and exact
   relation `CompositeMatch Q α`, gives totality and exactness of
   `CycleMatch μ m (CompositeMatch Q α)` for `twistedDistribution ν τ hτ A'`.

The Lean proof depends only on the standard axioms.
