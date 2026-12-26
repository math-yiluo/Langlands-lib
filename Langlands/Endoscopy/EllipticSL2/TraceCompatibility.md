# One normalized value on each regular elliptic trace

In the elliptic matrix calculation of T. Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, consider an
indexed family of quadratic presentations $d_i$. Write $V_i$ for the Haar
volume of the corresponding norm-one torus, $t_i$ for the pinning parameter,
$L_i$ for the chosen lambda scalar and $\kappa_i$ for the norm character.
For a family of torus functions $g_i$, `TraceCompatible` requires equality of
$$
  \frac{V_i}{\kappa_i(t_i)L_i}\,g_i(z)
  \quad\text{and}\quad
  \frac{V_j}{\kappa_j(t_j)L_j}\,g_j(w)
$$
whenever $z,w$ are regular and their embedded matrices have equal trace.
The scalar multiplier is `traceScalar`. Only regular points enter this
condition, and the indices may coincide.

`traceScalar_mul_regularTransfer` cancels the scalar factors and the
volume in the regular orbital formula for nonzero $L_i$. What remains
is a sum of two group integrals weighted by `factor` with lambda scalar
one. Under `LocalClasses`, `traceCompatible_of_regularTransfer` identifies
the sums by `TraceFibre`, permuting the representatives, using conjugacy
invariance of the group integral and comparing the factors on the common
trace fibre. All members use the same group measure, group function and
absolute value.

For continuous families with nonzero lambda scalars, `TraceCompatible.inv`
deduces inversion invariance by comparing a point and its inverse and then
using density of the regular set. `TraceCompatible.eq_of_representatives`
proves equality of two such compatible families as soon as they agree on
one index in each represented square class. Each regular trace occurs in
the chosen presentation of its class, and density again determines the
values at singular points.
