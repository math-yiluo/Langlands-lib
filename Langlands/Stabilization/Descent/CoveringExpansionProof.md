# Comparing the transfer vectors after substitution

`coveringExpansion` proves [CoveringExpansionStatement](CoveringExpansion.md).
The identity holds eventually on the common filter of regular rows, with
the same set of rows working for every source test.

For each branch \(y\), apply [DescentGermStatement](DescentGerm.md) to
the given factor law. The hypothesis that the linear perturbation vanishes
eventually makes the exponential one. Thus the set of arguments on which
\(\widetilde\Delta_y=\delta_y\Delta_y\) belongs to the branch filter.
`Controlled` puts **all** arguments of branch \(y\) in this set eventually
on the row filter. Since the branch set is finite, `eventually_all` gives a
single condition for all branches. Intersect it with `Coordinates`. The
number of terms can vary with the row without a uniform bound.

On each such row `compareCoefficients` expands the two vectors. In the
local sum the term with argument \(x_t\), weight \(w_t\) and label \(j_t\)
is \(w_t\Delta_y(x_t)e_{j_t}\). The linear map
[`Matching.substitute`](../../Endoscopy/SimultaneousTransfer/CompositeRows.md)
sends \(e_{j_t}\) to the kernel vector \(K_y(j_t)\). Including the given
branch scalar, the coefficient of this vector in the substituted term is
\[
  (n_y^{-1}\delta_y)(w_t\Delta_y(x_t))
     = n_y^{-1} w_t\widetilde\Delta_y(x_t).
\]
This is precisely the multiplier in `globalVector`. Summing over terms
and branches proves equality in the ambient space of finitely supported
vectors, even for repeated labels or cancelling terms.

Evaluating equal vectors against the source orbital family gives equal
rows. `Matching.SumData.formula` uses the assumed orbital descent on the
supports of the local rows to express the result on a test \(f\) as
\[
  A_{\mathrm{parent}}(f) =
  \sum_y n_y^{-1}\delta_y\,R_{y,\mathrm{child}}(\mathrm{down}_y f),
\]
where \(R_y\) is the composite local matching. In particular, orbital
descent is needed only for the assertion on tests.

The calculation uses the comparison of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.5.7(i)–(ii),
p. 826, as applied to the simply connected cover in VII.5.9, pp. 831–832.
It assumes the factor laws, vanishing on the chosen families and the
geometric expansions with their specified normalizations.
