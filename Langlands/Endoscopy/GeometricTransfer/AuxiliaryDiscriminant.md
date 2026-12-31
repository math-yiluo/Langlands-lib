# Discriminants under auxiliary projection

The auxiliary central extension in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.3 and I.4.11(i), permits a comparison of the normalizations in `ArchIntegrals.stable` and the archimedean single-datum matching relation. This module derives the comparison at the level of determinants over the ground field before taking any absolute values.

Suppose a surjective linear map $\pi:V\to W$ intertwines $a$ and $b$, with $a$ acting trivially on $\ker\pi$. Put $f=1-a$ and $g=1-b$. If $\ker f^2=\ker f$, then $\pi$ induces an isomorphism
$$
V/\ker f \longrightarrow W/\ker g.
$$
Indeed, $g\pi v=0$ puts $fv$ in $\ker\pi$, so $f^2v=0$ and hence $fv=0$. Surjectivity descends directly. The resulting `movingQuotientEquiv` takes the class of $v$ to the class of $\pi v$ by `movingQuotientEquiv_apply`. In finite dimensions the induced map intertwines the quotient endomorphisms of $f$ and $g$. Taking determinants gives `movingDet_surjective`.

For an auxiliary extension $J\to H$, `movingDet_project` applies this argument to the differential of projection. The torus kernel is smooth, so the projection is smooth and its differential surjective. Equivariance follows by differentiating the identity for the twisted adjoint actions. The kernel of the differential is the image of the Lie algebra of the central torus, fixed by the upstairs action. At a twisted semisimple point, `sub_adjointDifferential_of_twistedSemisimple` gives the required kernel equality for the geometrically inner upstairs twist.

At a regular representative in a stable transversal, the projected moving determinant thus equals the upstairs determinant there. Geometric conjugacy preserves the latter by `TwistedTransferFactor.movingDet_geometric`, giving equality with the upstairs determinant at the base point (`movingDet_project_rep`). Over the archimedean fields, taking square roots of normalized absolute values yields `ArchIntegrals.projected_root` and proves `ArchIntegrals.SameRoots` for all norm rows via `ArchIntegrals.sameRoots`.
