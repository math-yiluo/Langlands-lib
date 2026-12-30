# Split dilation and the phase torus of a multipliable wall

The calculation is internal to the rank-one model for the same-Levi integral of AGIKMS, arXiv 2410.13504v3, Appendix A.6, p. 151. Work in `SU21.group ℝ ℂ` with the coordinates of `Langlands.Endoscopy.SU21.Coordinates`. Write $w$ for its pinned Weyl element, and $m(a)$ for the diagonal with entries $a,\bar a/a,1/\bar a$.

For $x=(\xi,t)$ the function `upperMatrix` uses $b=-\bar\xi/\sqrt 2$ and $c=-it$ in $n(b,c)$. Every upper unipotent occurs, since a trace-zero number has zero real part and one can solve for $\xi$ by division and conjugation. `lowerMatrix` conjugates by $w$. Using `SU21.n_inv` and multiplying out gives the first column of its inverse as

$$ (1,-\xi/\sqrt 2,|\xi|^2/4+it)^{\mathsf T}. $$

The choices $m(e^{-i\delta})$ and $m(e^s)$ define `phaseMatrix` and `splitMatrix`. Right multiplication by their product scales the first column by $e^{-i\delta}e^s$. The relation `SU21.w_mul_m` sends $a$ to $1/\bar a$ on crossing $w$, fixing the phase and negating the split coordinate. Inverting the split element also negates the coordinate.

`splitMatrix_dilates` conjugates `upperMatrix` by `splitMatrix 1`. Moving $m(e^{-1})$ to the left by `SU21.n_mul_m` multiplies $b$ by $e$ and $c$ by $e^2$, which gives the `dilation` of the exponential frame calculation. No ambient root map or identification with an exponential basis is assumed here.
