# Generic central shifts into the equisingular locus

In Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), III.2, p. 49, one approaches a point of a Levi Lie algebra by adding generic elements of the Lie algebra of the split centre. This module isolates the centralizer conditions for these shifts.

For an affine group scheme $M$ over $F$, `splitCenterLie M` is the $F$-linear span in $\mathfrak m$ of the differentials at $1$ of central $F$-cocharacters, evaluated on the unit tangent vector of $\mathbb G_m$. This describes the shift space directly in terms of cocharacters.

`GenericLieShiftStatement` takes a nonarchimedean local field $F$ of characteristic zero, affine group schemes $G,M$ locally of finite type over $F$, and `LeviCoordinates` giving the inclusion $i$ of $M$ in $G$. It asserts that the shift space is fixed pointwise by $M(F)$ and commutes with $\mathfrak m$. There is a single direction $d$ in the shift space such that for each $X\in\mathfrak m$ a dense open subset $U_X$ of the shift space has both properties below.

* For each shift $z$, all but finitely many $t\in F$ satisfy $z+td\in U_X$.
* For $z\in U_X$, the stabilizer of $di(X+z)$ in $G(F)$ equals the image of the stabilizer of $X$ in $M(F)$. Its Lie algebra counterpart $\ker\operatorname{ad}(di(X+z))$ equals $di(\ker\operatorname{ad}(X))$.

The topology is the local field topology. The uniform direction and finite exceptional sets refine the genericity used in III.2. A cocharacter defining the Levi supplies a direction whose differential separates the distinct weights in a faithful representation. Invertibility of the commutator on the quotient by the weight-preserving matrices then gives an open condition that fails at only finitely many parameters along each such line. The statement concerns rational stabilizers and Lie centralizers separately and makes no assertion about the existence of limits of orbital integrals.
