# Folded coroots before endoscopic root matching

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.3, pp. 150–151, uses the map from the connected fixed torus to the quotient by the twist and takes the inverse of the resulting isomorphism on rational cocharacters for $j_*$. The centralizer coroot formulas occur in Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, 2006 manuscript, §3.3, pp. 27–28. They enter the nonstandard comparison in §3.6, pp. 33–34. The reflection argument here derives an input to that comparison.

`DiagramFixedLattice` isolates the part of this calculation independent of the choice of endoscopic subsystem. It records a based twist, its integral torus quotient and the inclusion of the full fixed lattice from a second root datum $G$.

The auxiliary diagram replaces the two endoscopic systems by tori. Their cocharacter lattices are the quotient lattice and the coroot lattice of $G$, respectively. Their derived groups have zero lattice and their root tables are empty. The original and fixed root systems stay unchanged. This lets the fixed-torus argument of `DiagramRestrictionFibre` give `regular` and the reflection argument of `DiagramReflectionLift` apply before any matching table is available.

`Reflections` consists of lifts to automorphisms of the original root datum of the coreflections of $G$. Suppose the root indexed by $j$ restricts in the sense that $\beta_j=n\alpha_i|_{Y^\theta}$ for an indivisible restriction and $n>0$. Write $S$ for the sum of the orbit of $\alpha_i$ and $N$ for the corresponding sum of coroots. Assume $nc S(\alpha_i^\vee)=2$. Then `Reflections.coroot` proves

$$g(\beta_j^\vee)=c N.$$

Indeed the norm character exists on the quotient. Its pullback evaluated on $\alpha_i^\vee$ is the Cartan column sum over the restriction fibre, by `rootNorm_apply`. The lifted reflection gives $n S(\alpha_i^\vee)g(\beta_j^\vee)=2N$. Multiplication by $c$ and cancellation of $2$ on the free lattice prove the formula. The pairing hypothesis is designed to be supplied by the root and coroot on the first endoscopic side.
