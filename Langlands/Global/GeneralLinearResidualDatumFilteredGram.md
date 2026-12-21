# Realizing height differences on packet Gram forms

Suppose the family $v(y)$ in a complex inner product space has a vector $w$
with $\langle w,v(y)\rangle=\chi_s(y)$, where $\chi_s$ is the height
character. Write $G(y,z)=\langle v(y),v(z)\rangle$. Replacing $v(y)$ by
$v(y+u)-cv(y)$ applies two difference operators to its Gram form. On the
first argument `gramLeftDifference` subtracts $\bar c$ times the original
form from its translate by $u$. On the second the corresponding scalar is
$c$. When $\chi_s(u)\ne c$ the new family still realizes the evaluation
by rescaling $w$ by the conjugate of $(\chi_s(u)-c)^{-1}$.

`exists_gram_of_left_differences` uses these identities to produce a family
with the same evaluation and Gram form in a specified submodule stable
under translations in the second argument. The hypothesis requires just
that the iterated first differences of $G$ lie in the submodule. In the
induction step pull the submodule back by the last first difference. That
preimage is stable under second translations since these commute with the
first difference. Apply induction and then take the last difference of the
vectors. Closure in the second argument gives the result.

For a plane integral, `groupedEntry_leftDifference` takes the first
difference inside the integral. Polynomial bounds for the coefficients on
the plane give integrability through `integrable_weightedPlaneKernel` and
the constant norm of the Weyl test there. The integrand acquires the factor
$\chi_z(u)-c$ at spectral parameter $z$, since the integral is conjugated.
`exists_gram_of_wallMultiplier` iterates this calculation for the product
of unit-wall factors in `wallMultiplier`, assuming polynomial bounds for
all partial products on the initial plane.

`HasDominantBounds.exists_gram_of_segment` selects all ordered equal-label
pairs with $s_i-s_j\ne1$ and chooses the multiplier nonzero at $s$.
`multiplier_segment` on a constant segment gives the partial product
bounds. On the full segment the left endpoint only needs the strict gap
bound on the remaining pairs. The regular plane shift transfers submodule
membership there to the multiplied integral at the initial endpoint, so
the construction above applies. Both endpoint profiles must be weakly
decreasing, and the initial one must have strict gaps on all equal-label
pairs.
