# Cocharacter localization over the completion

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.7, Theorem 3.7.3 (p. 47), uses local
cocharacter quotients in the localization diagram. This page identifies
the target of the orbit sum with the local group defined using the tori
over the completed field. The calculation works for any homomorphism
$q:S\to T$ of tori over a number field $F$. In the diagram, $T=S/Z$.

Fix a place $v$ and the chosen embedding $\bar F\to\overline{F_v}$.
`completionLattice` extends a cocharacter along this embedding, then
identifies the base change from $F$ with the iterated base change through
$F_v$. The first map is bijective because the torus splits over $\bar F$.
The construction follows the field transport used in
`Langlands.Stabilization.Elliptic.LocalTorusTransport` and allows arbitrary
field universes. `completionLattice_action` intertwines the action via the
decomposition homomorphism with the local action. `completionLattice_map`
uses naturality of the base change isomorphisms to show that the map on
lattices induced by $q$ commutes with this extension.

Write $Y=X_*(S)$, $\bar Y=X_*(T)$ and $D_v$ for the stabilizer of the
chosen place. Then `completionLattice_augmentation` identifies
$I_{D_v}q_*Y$ in $\bar Y$ with $I_{\Gamma_v}q_{v*}X_*(S_{F_v})$.
Indeed, each stabilizer element comes from a local automorphism. The two
compatibilities take the corresponding generator to a local generator.
Conversely, every local cocharacter of the source comes from one over
$\bar F$, and the image of every local automorphism fixes the place.
This gives equality of the two spans after transport.

Passing to quotients and restricting to torsion gives
`completionPlusEquiv`. Composing with the orbit sum gives
`torusLocalization` with values in `Rigid.YbarPlusTor` for the base change
`completionMap v q`. By `torusLocalization_support` its support lies in
the finite set of base places below the support of a representing divisor.
The comparison with localization in cohomology requires further input.
