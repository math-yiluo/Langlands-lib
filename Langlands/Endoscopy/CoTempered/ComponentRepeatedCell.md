# Repeated stable cells

This is an internal step for the alternating sum of traces in the
component comparison of AGIKMS Appendix B. A cell for a given representative
can occur for different target parabolics. To cancel two contributions
one needs the operators on those occurrences as well as the induced
representations.

`Support.StableCell.Agrees` concerns two stable cells at the same
representative with a common refinement subgroup. It requires a common
image `U` of the intersections with the two target radicals under the
source projections, equal relative Haar characters on the refinement,
and congruence of the projected source points modulo `U`.

Suppose the inducing representation is identified with the pullback of
a source representation times a character trivial on `U`.
`Agrees.equiv` identifies the two inducing coefficients through the
source Jacquet space. The two scalar factors agree separately by the
character condition and the Haar hypothesis. Congruence of the points
makes the actions agree on the Jacquet classes. Surjectivity of the class
map therefore proves equivariance on the whole coefficient.

`Agrees.equiv_class` sends the class of each vector to the class of that
same vector. The left translation correcting the outside action is unique
for the fixed representative by cancellation. Thus `Agrees.presented`
transfers the direct presentation of any piece from the second occurrence
to the first, including its operator. The hypotheses defining `Agrees`
remain to be checked in each application.
