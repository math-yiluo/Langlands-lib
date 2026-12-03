# Haar modulus for upper unitriangular entry patterns

Let \(H\) be a subgroup of upper unitriangular matrices whose
membership is given by vanishing in a specified set of strictly
upper positions. `patternCoordinates` maps \(H\) homeomorphically to
the product of copies of \(F\) indexed by the allowed positions.
Its inverse extends the coordinates by zero in the forbidden
positions and uses the upper unitriangular entry chart.

Order the allowed entries by the distance \(j-i\) above the
diagonal, with a lexicographic tie-break. In the matrix
multiplication formula, left translation adds to an entry a term
depending only on coordinates of smaller distance. Thus each left
translation acts by a triangular shear in the ordered chart.
`pattern_mulEquivHaarChar` applies the triangular Haar modulus
theorem and scalar Haar scaling over the nonarchimedean local field.
For a continuous group automorphism acting entrywise by
\(x_{ij}\mapsto(t_i/t_j)x_{ij}\), the scaling is the product of
\(\lvert t_i/t_j\rvert_F\) over the allowed entries, with the
normalized absolute value. This deduction also applies when the
pattern is an intersection of a standard unipotent pattern with
the zero conditions of a conjugated parabolic.
