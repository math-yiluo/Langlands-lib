# Triangular descent at a selected occurrence

Fix an occurrence $i$ in a system $S$. `DescentEndpoint.Needed S i k`
means that $k=i$ or the triplet at $k$ is quasi-split inner. Every
proper endoscopic child of any occurrence belongs to this family.
The argument of MW VII.3.4, p. 790, can therefore recover the
comparison at $i$ using the inner occurrences alone for the recursion.

`OnLocus` requires `DescentEndpoint.Compared` for each needed occurrence
at the nonexceptional parameters passing the four tests of VII.3.7,
p. 794. These are the level condition, ellipticity, local realization
and character admissibility. The chambers and torus may depend on the
occurrence and parameter. The centralizers and parameter places are
fixed throughout. The general support hypotheses `SupportData`, the
root comparison and inner exclusion are separate assumptions on the
system. The restriction to needed occurrences concerns the comparisons
of rows, including those used with the zero test.

`DescentEndpointRestrictedStatement` uses the following reductions.

* On this locus the fibre comparison gives the invariant coefficient
  as the reciprocal expansion. Elsewhere on good parameters failing
  a support test, `DescentSupportedStatement` with the inverse square
  of the component order as multiplier gives zero for both distributions.
* On inner occurrences the exceptional case is excluded. Induction on
  the simply connected dimension determines `P.SA` on good parameters
  by subtracting the weighted transfers from the invariant coefficient.
  `ParameterPlacesStatement` carries goodness down each norm fibre using
  the root comparison of VII.1.7 (3), p. 765. Thus each child value in
  the transfer is the corresponding `DescentReciprocal.value`.
* Replacing the child values and, when present, the principal value
  in `P.AE` gives the reciprocal expansion at all needed good parameters.
  It vanishes when a support test fails, and it agrees with the invariant
  coefficient away from the exceptional set.

This last equality supplies the good-parameter part of the reduction
of VII.3.5. It keeps the weighted transfers and the correction for the
component factors in VII.3.2, p. 789, and VII.5.8–9, pp. 828–833. The
statement makes no comparison with the invariant coefficient at a
remaining exceptional parameter.
