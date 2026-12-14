# Projecting a single Artin–Hasse factor in Cartier series

For a commutative ring $R$ of characteristic $p$, `ahFactor p j r` evaluates the Artin–Hasse series at $rX^{1/p^j}$ in the Cartier series ring $C_p(R)$ cut at exponent $p$. This monomial has $p^{j+1}$-st power zero, so evaluation makes sense for arbitrary $r$.

The formula `project_ahFactor_coeff` gives the covector with entry $r$ at $j$ and zero elsewhere. With coefficients in another Cartier series ring, `project_ahFactor` expresses the result using `spike`. This is the single-entry calculation for expanding pairings in two series variables.

The proof uses the finite sum for `ArtinHasse.value` and the multiplication formula for monomials. Below the cutoff, only multiples of $1/p^j$ contribute. The constant term is one and all coefficients strictly between zero and $1/p^j$ vanish, giving projectability. On a grid of step $1/p^N$ with $N\ge j$, the coefficients below the cutoff agree with those of `ArtinHasse.piece` of degree $p^{N-j}$. To compute entry $i$, we take a sufficiently fine grid with $N\ge i$ and use `coord_congr` up to degree $p^{N-i}$. The formula follows from `ArtinHasse.coord_piece` and injectivity of powers of $p$.
