# The contragredient of a `κ`-lift: proof

`Langlands.BaseChange.cyclicInductionKappaLiftContragredient` proves
`CyclicInductionKappaLiftContragredientStatement` (Henniart–Herb, *Automorphic induction for
`GL(n)` (over local non-archimedean fields)* (1995), 4.5, Proposition (c), printed p. 149) at
its four universe parameters: if `π` is a `κ`-lift of `τ` with operator `A` and constant `c`,
then `π̌` is a `κ`-lift of `τ̌` with operator `A' = kappaTranspose hπ.1 hA` (the map
`ℓ ↦ ℓ ∘ A` on the smooth dual) and constant

`c' = c · κ(ε)`, `ε = inversionSignUnit F d m = (−1)^{m² d(d−1)/2}`.

The irreducibility hypotheses on `π` and `τ` are not used.

HH prove (c) by a calculation with their Proposition 3.11 and the realizations of `π̌` and
`τ̌` through transpose-inverse. The proof here compares the two sides of the lift identity
directly on inverted test functions.

## The proof

1. **Admissibility.** `GL_{md}(F)` and `GL_m(E)` have arbitrarily small compact open subgroups
   (van Dantzig, `Topology.LocallyProfiniteProof.vanDantzig`), so the smooth contragredients
   of the admissible `π` and `τ` are admissible
   (`isAdmissible_smoothContragredient_of_compact_cofinal`).
2. **The intertwiner.** `c' ≠ 0` since `κ(ε)` lies on the unit circle, and `A'` is a
   `κ`-intertwiner of `π̌` (`IsKappaIntertwiner.kappaTranspose`, module
   `Langlands.BaseChange.KappaLiftContragredientTrace`).
3. **Haar measures.** A Haar measure on `GL_n` of a nonarchimedean local field is right
   invariant (`generalLinear_haar_rightInvariant`, after `Measure.Regular` from second
   countability), hence invariant under inversion (`isInvInvariant_of_isMulRightInvariant`).
4. **The trace identity.** Let `φ`, `f` be matching Schwartz–Bruhat functions supported in the
   regular sets. Then
   - `tr(π̌(φ) ∘ A') = tr(π(φ(·⁻¹)) ∘ A)` (`twistedDistribution_kappaTranspose`);
   - `tr τ̌(f) = tr τ(f(·⁻¹))` (`Character.distribution_smoothContragredient`);
   - `φ(·⁻¹)` and `κ(ε) f(·⁻¹)` are matching (`AreKappaMatching.inversion`, module
     `Langlands.BaseChange.KappaLiftInversionMatching`; the continuity of
     `restrictionEmbedding b m` it needs is `isClosedEmbedding_restrictionEmbedding`), and
     they are supported in the regular sets because inversion preserves regular semisimplicity
     (`isRegularSemisimple_inv`).

   The lift identity for `π` at these functions gives
   `tr(π(φ(·⁻¹)) ∘ A) = c · κ(ε) · tr τ(f(·⁻¹)) = c' · tr τ̌(f)`.
