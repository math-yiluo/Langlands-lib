# Fixed centres in common Levi coordinates

This is an auxiliary root-datum statement for J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 161–162 and 165–170 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The Levi and its ambient group use the same torus, possibly embedded as a proper subtorus of the common dual torus. The comparison uses the fixed centres with their component groups.

`TorusLeviChart M H` gives an isomorphism $u:Y_H\to Y_M$ of the character lattices of the two dual tori. It intertwines the actions and the restrictions of ambient characters. A stable subset $J$ of the simple indices of $H$ specifies the Levi. The images under $u$ of the corresponding simple coroots must generate exactly the integral coroot lattice of $M$. These conditions concern tori, actions and integral spans. They do not assert that an embedding of the full dual groups has been constructed.

`TorusLeviChartStatement` has three conclusions for a finite acting group.

* The two placed fixed centres satisfy `IsLeviCenterPair`.
* If a family $\Phi$ of characters in the common coordinates restricts onto the set of coroots of $H$, then the placed fixed centre of $H$ is the intersection of that of $M$ with the annihilator of $\langle\Phi\rangle$.
* Suppose $h$ maps a real space $R$ onto the directions of the placed fixed centre of $M$, and the coordinates $r$ in $Y_M$ give $h$ on $R$ by restriction along the character map. Then $r(R)$ is exactly the direction space of the fixed centre in the original torus of $M$. Cutting $R$ by the equations $r(x)(u(\check\alpha))=0$ for the coroots of $H$ and applying $h$ gives exactly the directions of the placed fixed centre of $H$.
