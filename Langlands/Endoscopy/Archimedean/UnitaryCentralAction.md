# Central derivatives on a unitary block

In *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 428, Mœglin and Waldspurger use left translation to define the action of the enveloping center on tests. IV.3.4, pp. 461 and 463, uses infinitesimal characters to control the spectral types occurring in transfer. `UnitaryCentralActionStatement` gives the operator calculation for a unitary ordinary representation with a common generalized infinitesimal character. This applies before composition with a twisted operator.

Let $R$ be a real reductive model and $V$ an admissible unitary Hilbert representation with generalized infinitesimal character $\chi$ on its Harish-Chandra module. For an element $z$ of the complex enveloping center, use `expChartEnvelopingEquiv` to transport $z$ to the tangent Lie algebra formulation. Then $z$ acts as $\chi(z)$ on every smooth vector. `centralTest R z` is the corresponding action by left regular differentiation on smooth compactly supported functions. For every Haar measure, such function $f$ and vector $x$,
$$
 \int_G (zf)(g)V(g)x\,dg=\chi(z)\int_G f(g)V(g)x\,dg.
$$

The extra force of unitarity here comes from formal adjoints on smooth vectors. The difference between the central operator and the given scalar commutes with its formal adjoint. Its generalized zero vectors therefore lie in its kernel. Harish-Chandra vectors are dense, so testing against the formal adjoint gives vanishing on every smooth vector. The integrated formula follows by the intertwining identity for smooth integrated tests. The assertions do not require irreducibility or a trace-class assumption.
