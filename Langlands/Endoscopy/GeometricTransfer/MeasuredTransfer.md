# The Haar lines in geometric transfer

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2, I.5.1 (p. 119) and I.5.7–8 (pp. 133–138), use the measure line on
tests and its dual on distributions. This module expresses the maps of
[FiniteSum](FiniteSum.md) on the tensor products using the
[Haar line](../../Analysis/Local/HaarLine.md).

For Haar measures $m,n$ on $G,H$, respectively, `withMes` transports a
linear map $L:V\to W$ to a map from $V\otimes\mathrm{Mes}(G)$ to
$W\otimes\mathrm{Mes}(H)$ via the two coordinate isomorphisms. It takes
$x\otimes m$ to $Lx\otimes n$. Given a reverse map $R$ on distributions,
`withDualMes` transports it in the dual coordinates and takes
$d\otimes n^*$ to $Rd\otimes m^*$ for the corresponding dual bases.
`pairing_transpose` proves that if $R$ is the restricted transpose of $L$,
the transported maps are adjoint under contraction. The proof applies the
coordinate formulas inside the two pairings.

In `LocalFamily.GeometricParameters`, `measuredTests` uses each component
of the test transfer, the source Haar measure and the stable Haar measure
on the group downstairs. `measuredTransfer` uses the corresponding
geometric distributions, with the dual of this same downstairs line on the
auxiliary side. `measuredTransfer_pairing` gives their adjunction.

`measuredSum_coord` computes the coordinate of the sum by linearity.
`measuredSum_surjective` takes a preimage in fixed coordinates and applies
the inverse dual coordinate isomorphism at every elliptic datum. It assumes
an injective matching map and the parameter and orbit hypotheses of
`FiniteSum`. The formulas use the measures in that local family. Comparing
the orbital quotients of two separately normalized families requires
compatibility of their test maps under the change of measures.
