# Conjugated restrictions of a compact test

For a Levi chart $j:\widetilde M(F)\to\widetilde G(F)$ and $g\in G(F)$, `conjugateLeviTest` is the complex linear map

$$ f\longmapsto R_g f,\qquad R_g f(y)=f(g^{-1}j(y)g). $$

The conjugation here uses the twisted space actions. The test is locally constant by continuity of the maps involved. To bound its support, conjugate the compact support of $f$ back by $g^{-1}$, take the preimage by the closed embedding $(y,u)\mapsto j(y)u$ from the parabolic chart and project onto the first factor. This compact set contains the support, by taking $u=1$.

`leviImage` is the subgroup of $G(F)$ given by the image of the Levi group map. These constructions are used to integrate first in the Levi in the equisingular case of Mœglin–Waldspurger, volume 1, II.1.2, pp. 185–186, toward the local representation of II.1.7(4), p. 199.
