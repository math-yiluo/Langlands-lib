# The finite étale Galois trace after pullback

Let \(g\colon Y\to X\) be a surjective finite étale morphism with a finite
Galois action \(\rho\) over \(X\). Write \(c_a\colon Lg^*\simeq
L\rho_a^*Lg^*\) for the composition comparison and \(\varepsilon\) for the
counit of \(Lg^*\dashv Rg_*\). For a derived coefficient object \(M\) on
\(X\), `DerivedGaloisTracePullbackStatement` expresses the pullback of the
derived Galois trace as

\[
 Lg^*(\operatorname{Tr}_{g,M}) =
 \sum_a c_{a,M}^{-1}\circ L\rho_a^*(\varepsilon_{Lg^*M})\circ c_{a,Rg_*Lg^*M}.
\]

`derivedUnitTransport_comp_counit` takes the adjunction transpose of the
unit transport along a morphism over \(X\). The formula for the unit
transport as a conjugate and the inverse law of the adjunction hom
equivalence give the counit pulled back along that morphism.
`derivedGaloisAction_comp_counit` uses the identification of derived unit
transport along a deck map with the corresponding derived Galois action.

The source identity for `derivedGaloisTrace_pullback` is
`ProEtale.CondensedRing.derivedGaloisTrace_comp_derivedUnit` in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.GaloisCoverTrace`.
It expresses the trace followed by the unit as the sum of the actions.
The proof applies the additive functor \(Lg^*\) and composes with the
counit. The triangle identity removes the unit on the trace side, and
the transported counit formula evaluates each summand.
