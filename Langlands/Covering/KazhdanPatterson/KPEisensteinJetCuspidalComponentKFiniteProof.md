# Vanishing of non-Borel cuspidal components for compact-finite Eisenstein jets

`kpEisensteinJetCuspidalComponentKFinite` proves
`KPEisensteinJetCuspidalComponentKFiniteStatement` at universes `u` and `w`.
The proof fixes the section \(f\) whose series is regularized.
`kpCoverFrechetContinuationKFiniteReduction` applies
`coverEisensteinMeromorphicContinuation` to the Kazhdan–Patterson covering.
The compact-finiteness and section hypotheses then give Fréchet meromorphic
continuation for \(\nu\mapsto \mathrm{Eis}(\nu,f)\).

`kpEisensteinJetCuspidalComponent_of_section_continuation` uses this continuation
and `kpEisensteinSeriesCuspidalComponent`. The latter proves vanishing of the
cuspidal pairings in the chamber of absolute convergence. The estimates on the
Fréchet local numerators extend the vanishing to the pairing with the
regularized series and justify integrating the Cauchy formula for the line
derivatives. The resulting zero pairing and the height bound of the smooth jet
give `KPHasVanishingCuspidalComponent` for each non-Borel block shape.
