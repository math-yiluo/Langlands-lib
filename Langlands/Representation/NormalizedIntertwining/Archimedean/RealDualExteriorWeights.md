# Exterior weights allowed by a triangular functional

`RealDualExteriorWeights` starts with a functional $p$ on a pair module $X$ for $\mathrm{GL}_n(\mathbb R)$. Its diagonal eigenvalues are $\lambda+\rho$ and it kills all strictly upper triangular matrix units. Form the tensor product with the dual exterior power of degree $r$ twisted infinitesimally by $c$ times the trace. The functional `wedgeSlice` at an exterior vector $v$ evaluates $x\otimes q$ as $p(x)q(v)$. Assume that for every central operator of value one at $\chi$, some such slice is nonzero on its image.

Then $\chi$ is the normalized character with coordinates
$$
\lambda_i+c-\mathbf 1_{i\in S}
$$
for the image $S$ of an injection from $\mathrm{Fin}\,r$ to $\mathrm{Fin}\,n$. Moreover, whenever $b<a$ and $p$ kills the action of $E_{ab}$, membership of $a$ in $S$ implies membership of $b$ in $S$.

This is a consequence of `realFunctionalSpectrum` and the matrix action `shiftedWedgePair_unit`. Use the slices at exterior monomials indexed by all maps $f$ from $\mathrm{Fin}\,r$ to $\mathrm{Fin}\,n$. They detect the required central images because they include a basis of exterior vectors. Repeated indices give zero. On distinct indices, the exterior derivation for $E_{ab}$ replaces a selected $b$ by $a$ and gives zero when $b$ is absent. In the dual action this term has a minus sign. For $a=b$ it gives precisely the displayed correction. For $a<b$ the replacement strictly decreases the sum of the selected indices, which gives triangularity.

The witness supplied by `realFunctionalSpectrum` has a nonzero monomial coefficient, hence its index map is injective. If it selected $a$ but missed $b<a$, replacing $a$ by $b$ would give an injective map of smaller degree. The coefficient for this smaller map vanishes even after applying $E_{ab}$ to the witness. When $p$ kills $E_{ab}$, the slice formula equates this zero to the negative of the original nonzero coefficient. This proves the additional restriction.
