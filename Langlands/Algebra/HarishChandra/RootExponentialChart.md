# Polynomial charts from ordered root exponentials

For each coordinate in an ordered list, `truncatedExp` supplies a polynomial
matrix which is the exponential when the indicated matrix power vanishes.
The chart adds the unlisted coordinates to the base point and then applies
the exponential matrices. Evaluation commutes with the resulting product.

The constant term of a factor is the identity. Its linear term is the
matrix assigned to its coordinate. At the base point the linear columns
therefore consist of the infinitesimal actions for the listed directions
and identity columns for the unlisted directions. If the listed columns
are diagonal with unit entries, `PolynomialFormalInverse` gives existence
and uniqueness on formal arcs. The product formula transports inverse
parameters along maps of series that respect constants and preserve zero
constant term. Scaling the base and the unlisted coordinates scales the
image of the chart through linearity of the exponential matrices.

This is the coordinate calculation for conjugation by root exponentials at
a Cartan element. For a root direction \(e_\alpha\), its infinitesimal
action on \(h\) is \([e_\alpha,h]=-\alpha(h)e_\alpha\). The calculation also
applies when two opposite root directions are left in the slice.
