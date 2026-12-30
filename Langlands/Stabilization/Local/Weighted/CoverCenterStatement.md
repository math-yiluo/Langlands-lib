# Central translates in the covering chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.3.1, p. 346, give the unique decomposition into central
translates and the formula for the reverse transpose. `CoverCenterLaws`
uses the non-archimedean characteristic-zero chart of pp. 343–345,
with the regular passage hypotheses, finite representatives for the
full image and invariant clopen cuts around finite orbit supports.

Put \(D^\star=D_{\rm géom}(V,\omega)^\star\), the distributions carried
by \(q(V^\star)\). Translation \(J_z\) is specified on compact tests by
\((J_z b)([f])=b([y\mapsto f(zy)])\). The classes use the normalized
orbital integrals of the target, with the character \(\omega\).
The assertion gives the linear equivalence
\[
 \bigoplus_{z\in Z(F)} D^\star \longrightarrow D_{\rm géom}(V,\omega),
 \qquad (b_z)_z \longmapsto \sum_z J_z b_z.
\]
Finite support is built into the domain. The transpose \(R=\iota^*_{G,G^\star}\)
has the same value on \(J_z b\) and on \(b\) included at the identity.
Thus for a target distribution \(\delta\) the formula is
\(R\delta=\sum_z R(j b_z)\), where \((b_z)_z\) is its inverse image.
By `CoverProjectionLaws` these summands are precisely the isotypic
preimages under the forward map. There is no averaging factor in this
sum. It uses the reverse extension constant in the central coordinate.
