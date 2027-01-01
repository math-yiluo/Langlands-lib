# Points of equality in the upper perverse bound

For a complex \(A\) of perverse degrees at most zero, `criticalSupport`
consists of the points at which the stalk condition for perverse degrees
at most \(-1\) fails. In terms of ordinary cohomology, these are the
points \(y\) with
\[
  H^i(A)_y\ne 0,\qquad \dim\overline{\{y\}}=-i
\]
for some \(i\). This set can include nonclosed points.

`finite_criticalSupport` proves finiteness on a finite type scheme over
a field. In each degree the nonvanishing locus is constructible by the
geometric fibre comparison and constructibility of the stalk zero locus.
Every point of such a locus specializes from a generic point of a
component of its closure. That generic point in turn specializes from a
point of the locus by `closure_subset_specializations`. Consequently
the maximal points under generalization in the locus form a finite set.

A strict specialization drops the dimension of the point closure by at
least one, by the height inequality for the specialization order. Thus
only maximal points in the given degree can satisfy the displayed
equality. Boundedness reduces the union over the degrees to a finite
union.

`le_of_avoids_criticalSupport` gives the stronger upper bound after
restriction to any locally closed subscheme avoiding all these points.
This follows from the stalk comparison and the dimension inequality
for an embedding. The intended application is to the restriction to a
relative line on a stratum of the base, where one degree of slack
suffices for the compact direct image.
