# Cutting a principal series section near a Bruhat representative

The positivity criterion in `PrincipalSeriesBruhatSupport` suggests choosing a section whose values on a given radical orbit are zero or one. This construction supplies such sections for the twisted Weyl calculation of Labesse (1990, Proposition 7′).

Let $P=MU$, let $x$ normalize $M$, and assume $x^{-1}Ux\cap P\subset U$. First, the right $U$-orbit and $P$-orbit of $P x^{-1}$ coincide. Indeed, the Levi factor of an element of $P$ can be moved to the left past $x^{-1}$. On the representatives $x^{-1}u$, $u\in U$, any principal series function depends only on the quotient point. Two representatives of the same point differ on the left by an element of $x^{-1}Ux\cap P$, on which the inducing character is trivial.

For a locally closed orbit in the locally compact Hausdorff, σ-compact setting, `Geometric.isOpenMap_cosetOrbitMap` sends an open subgroup of the radical fixing the section into a relatively open neighborhood of $P x^{-1}$. Hence the section on these representatives has constant value there.

`bruhatCut` sets the function to zero outside $P x^{-1} K$ for an open subgroup $K$. This preserves covariance, and one can intersect $K$ with an open subgroup fixing the original function to obtain smoothness. Given an open set containing $P x^{-1}$, `exists_bruhatCut` shrinks $K$ so that the projected support lies both in this open set and in the neighborhood above. If the initial value at $x^{-1}$ was one, the cut retains it and has nonnegative real part everywhere along $x^{-1} U$.
