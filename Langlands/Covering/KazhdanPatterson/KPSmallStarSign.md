# The quadratic star sign near one

Over a characteristic-zero nonarchimedean local field, `kpSmallStarSign` gives a neighborhood of the identity in $\mathrm{GL}_r(F)$ on which every regular semisimple element has `kpStarSign` equal to one. The residue characteristic may be two.

The square map preserves the neighborhood filter at one. If $x=g^2$ is regular semisimple, then $g$ commutes with $x$, so `regularMatrixCentralizerAlgebra` represents $g$ in $F[X]/(\chi_x)$. Injectivity of evaluation shows that this representative squares to the class of $X$. Its projections to the irreducible factors exhibit each root as a square. Thus all the corresponding quadratic Hilbert symbols are one. This proves `kpStarSign_regular_square`, leaving the quadratic entry sign for $-1$ and the root sum discriminant.

At the identity the discriminant is $2^{\binom r2}$ by the diagonal formula. It is nonzero and its Hilbert symbol with $-1$ is one since $2=1^2+1^2$. Continuity of the discriminant and local constancy of the quadratic entry sign at nonzero arguments finish the proof.
