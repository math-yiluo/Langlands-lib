# From endoscopic generators to an ambient torus action

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2, pp. 30–31, use agreement of the Weil actions on the endoscopic torus to put the ratio of lifts in the ambient torus. I.2.3, p. 33, retains this construction for real K-spaces. `MatrixTorus.Generators` gives a version for homomorphic sections in the matrix realization.

Assume the torus of fixed cocharacters lies in the endoscopic dual group. Take representatives in the endoscopic extension, consisting of a continuous homomorphism $a$ over the complex subgroup and an element $j$ over the odd generator. They must satisfy $ja(z)=a(\bar z)j$. On the smaller torus, $a$ centralizes and $j$ induces the prescribed involution.

Under `Regular`, every ambient dual group element centralizing the smaller torus centralizes the full torus, since it commutes with the angular points on all fixed cocharacters. Apply this first to the ratio of the twisted endoscopic element and the twisting matrix, then to the ratio of each representative with a given source reference section over the same Weil element. This proves the twist and both Weil action formulas on the full torus.

The square discrepancy $j^2a(-1)^{-1}$ lies in the endoscopic dual group and centralizes the smaller torus. Assume that this torus is its own centralizer there. For a finite free presenting lattice, `normalizing` now applies `MatrixTorus.lift` inside the endoscopic extension and produces a continuous homomorphic section normalizing the full torus, with the same torus coordinates and twist. `maximal_of_free` proves the required centralizer property when the character quotient is also free. No choice of representatives is inferred from an arbitrary splitting of the extension.
