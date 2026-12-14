# Decay under marginal estimates

`HasSplitDecay p q f` records two uniform bounds on complex values $f_i$.
The coordinates $q_i$ for nonzero values lie in one compact set, and for
each natural number $k$ the quantities $(1+\|p_i\|)^k|f_i|$ are bounded.
The indices may encode both a parameter and a point. These are the bounds
needed for families of Wigner transforms in real and finite coordinates.

`HasSplitDecay.pullback` allows a change of index that dominates the new
magnitudes by the old ones, bounds the new real norm by a fixed multiple
of the old norm, and keeps the new finite positions in a compact set
whenever the old ones are restricted to a compact set. The polynomial
bounds change by at most the $k$th power of the chosen constant, taken at
least one. `HasSplitDecay.majorant` applies
`exists_schwartz_majorant_of_decay` in a finite dimensional real space to
obtain a single Schwartz majorant on the real coordinates.

`HasSplitMajorants` asks a measure on $D\times J$ to admit nonnegative
integrable majorants of Schwartz magnitudes on $D$ restricted to compact
sets in $J$. Suppose this holds, and $|f_i|^2$ is bounded by the integral
of $|g_i(y)|$ with this integrand integrable, as in `HasSquareIntegralBound`.
If $g_i(y)$ has split decay for the paired coordinates $(p_i,y_1)$ and
$(q_i,y_2)$ then `HasSplitDecay.of_marginal` gives split decay for $f$.

Indeed, project the compact support onto the first finite coordinate.
Outside this projection every slice vanishes. For the estimate of order
$k$, multiply the integrand by $(1+\|p_i\|)^{2k}$. The joint decay of order
$l+2k$ controls the resulting expression with weight $(1+\|y_1\|)^l$ for
every $l$. A single Schwartz majorant in $y_1$ then suffices for all indices.
Use `HasSplitMajorants` on the second compact projection and take the
square root of the integral of the resulting majorant.
