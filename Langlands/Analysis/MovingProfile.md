# Boundary cancellation for moving cutoffs of differentiable profiles

`HasMovingProfile` is the finite-interval counterpart of the mixed-cutoff
calculation in `ExponentialTailStrip`. It accommodates the growing rates
in `RadialCutoff` and arbitrary differentiable boundary-valued profiles.
For $A>0$ and $a,c\in[0,A]$ it assumes

$$
\langle w_i(a),w_j(c)\rangle
=\int_{\max(a,c)}^A \langle f_i(u), f_j(u)\rangle\,du.
$$

Here $w_i(a)$ is a vector in the ambient space. The values of $f_i$
may lie in a different inner product space. The parameterization of the
vectors outside this interval is immaterial.

`strip_pairing` expands both differences $w_i(0)-w_i(a)$ in the inner
product and uses additivity on adjacent intervals. `strip_norm_sq` sums
this identity with complex coefficients $x_i$. Thus the squared norm of
the difference for a finite combination is the integral from zero to $a$
of $\|g(u)\|^2$, where $g=\sum_i x_i f_i$.

If $g(0)=0$, differentiability at zero bounds $\|g(u)\|$ by $C|u|$ near
zero. `strip_bound` bounds its square on the entire strip by $C^2 a^2$,
giving a squared norm at most $C^2 a^3$ for small nonnegative widths.
The constant may depend on the combination.

`negligibleBoundary` assumes that the original tails are orthogonal to
$S$ and that, for all sufficiently small times $t$, the tails shifted by
$K|t|$ are orthogonal both to $S$ and to its image at time $t$, for fixed
$K\ge 0$. The shifted combination gives the approximation required by
`HasNegligibleBoundary` since the cubic bound implies norm error $o(|t|)$.
