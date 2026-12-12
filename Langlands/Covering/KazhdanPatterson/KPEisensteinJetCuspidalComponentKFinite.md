# Cuspidal components of Kazhdan–Patterson Eisenstein jets of compact-finite sections

`KPEisensteinJetCuspidalComponentKFiniteStatement` specializes
`KPEisensteinJetCuspidalComponentStatement` at universes `u` and `w` by assuming
`IsInfiniteSubgroupFinite (kpCoverProjection D) (kpArchimedeanCompact K r) f` for the
section \(f\) whose series is regularized. Its right translates under the full preimage
of the archimedean standard compact subgroup span a finite-dimensional complex vector
space. The hypotheses on agreement with the Eisenstein sum in the dominant chamber and
on pointwise meromorphy on the common domain \(U\) still quantify over every section.

On the open set \(W\), \(G\) is a pointwise holomorphic regularization of the continued
series of \(f\). If its line jets are smooth metaplectic forms, each jet has vanishing
cuspidal component along every standard block parabolic subgroup with shape
`P ≠ BlockShape.singletons r`. The conclusion is the same weighted integrability and
pairing vanishing in `KPHasVanishingCuspidalComponent`.

The statement restricts the cuspidal-component calculation of Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series* (1995), II.1.7 and IV.1.9, for the series
of Kazhdan–Patterson, *Metaplectic forms* (1984), pp. 108–109, to the inducing sections
covered by `KPCoverFrechetContinuationKFiniteStatement`. In
`kpEisensteinJetCuspidalComponentKFinite_of_cuspidalComponent`, the all-smooth
proposition is applied to the chosen section using its membership in `kpEisensteinSections`.
