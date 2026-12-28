# Compatible torus levels and mass one

This module gives sufficient geometric hypotheses for the covering
measure comparison of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §4.4, pp. 144–146, to preserve the mass of the compact
subgroup. They are additional hypotheses on the stabilizers. Strong
regularity on the generic fiber alone does not supply them here.

For an ambient integral model \(M\) with first congruence subgroup
\(G_1\), `TorusLevel M U` consists of a torus with a reductive integral
model and a closed embedding on the generic fiber extending to a
morphism of models. Its integral points have image \(U\), and the map
on rational points of the special fiber is injective.
`TorusLevel.first_iff` uses naturality of reduction and this injectivity
to detect membership in \(G_1\) on integral torus sections. Pulling
back the relative index to the torus and using surjectivity of smooth
reduction gives
\[
 [U:G_1\cap U]=|\mathcal T(k)|,
\]
where \(\mathcal T\) denotes the torus model and \(k\) the residue field.

For a central covering with \(V=j^{-1}U\),
`CoverReduction.GoodTorusReduction` supplies such levels for \(U,V\)
and a product isogeny on the special fibers from the central model
and the upper torus model to the lower torus model. Only this residue
isogeny is used to compare orders. Its maps need not be specified as
reductions of particular lifts. `GoodTorusReduction.indices` applies
`CoverProduct.residue` and `residueCount` to get
\[
 [U:G_1\cap U]=|Z(k)|\,[V:H_1\cap V].
\]
For compact \(U\) containing the central integral level,
`GoodTorusReduction.ratio` substitutes this equality into
`compactProduct_congruence`. The common index is finite by openness
and compactness, so the ratio is one.
