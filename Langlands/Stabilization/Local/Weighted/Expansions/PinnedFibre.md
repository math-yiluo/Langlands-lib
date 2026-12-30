# Geometric correspondence on a fibre

In III.2.5, p. 333 of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, the comparison of the two notions of correspondence uses compatible Borel pairs. `PinnedFibreStatement` makes the resulting calculation conditional on an explicit square of pinned tori. It does not construct the endoscopic extension or choose compatible pinnings.

The setting is a characteristic-zero nonarchimedean local field and two `LocalMatching` records \(m,n\), with their norm charts, Weyl compatibility, factors, measure compatibility and finite transversals of rational orbits on strong rows. We have a source `CompactInclusion` and an `AuxiliaryFibre` on the stable side. Two translated inclusions \(L,R\) give the same maps on rational points as the source inclusion and the base map of the auxiliary inclusion. The smaller source twist is geometrically inner and the ambient source twist is the identity. The linear part of \(L\) is a closed embedding identifying the smaller group with the kernel of an fppf quotient by which the ambient group maps onto a torus.

`PinnedFibre` supplies homomorphisms \(s,r\) of the geometric source and target tori satisfying \(r\xi_m=\xi_n s\). Their embeddings in the ambient groups agree with the linear parts of \(L,R\) up to conjugation by \(x^{-1},y^{-1}\), respectively. The translated images of the two smaller origins are the twisted conjugates by \(x,y\) of the two ambient origins shifted on the left by \(u,\xi_n(u)\). Here \(u\) lies in the ambient source torus. The homomorphisms need not be surjective.

First these data give a `NormFibre` with exactly the two given inclusions. Second, for every geometric target point \(\delta\) twisted conjugate to a translate of the smaller target origin by its pinned torus, we have
\[
 L\bigl(\{p\mid m.\mathrm{chart.Related}(\delta,p)\}\bigr)
   =\{v\mid n.\mathrm{chart.Related}(R(\delta),v)\}.
\]
Here \(L,R\) act on geometric points, and the charts are those of the respective norm data. This assertion about entire geometric fibres has no regularity condition on \(\delta\). The rational strong-row comparison uses `NormFibreStatement` separately.
