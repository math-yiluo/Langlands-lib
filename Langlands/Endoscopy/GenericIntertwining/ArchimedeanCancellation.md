# Cancellation and specialization in a gallery

## The chamber argument

`RootArrangement.Labeling` assigns to each label \(i\) a chamber \(C_i\)
in a finite reduced arrangement. Every crossing of a wall from a labelled
chamber must have a label on the other side. Different labels can have the
same chamber, and their spaces \(E_i\) can be different.

Suppose maps \(T_{ij}:E_i\to E_j\) satisfy

* \(T_{jk}T_{ij}=T_{ik}\) when \(C_i\cap C_k\subset C_j\),
* \(T_{ij}T_{ji}=1_{E_j}\) when \(C_j\) is obtained from \(C_i\) by crossing
  a wall.

Then the first equality holds for every triple. `Labeling.comp` proves
this using `RootArrangement.Chamber.gallery`. Fix \(i,j\) and move from
\(C_j\) toward \(C_k\). If a step goes from label \(l\) to label \(m\)
and changes the sign of \(a\), then \(a\in C_j\) and \(C_j\cap C_m\subset C_l\).
Thus one can append \(T_{lm}\) to the product already computed at \(l\).
If \(a\in C_i\), additivity applies to \(i,l,m\). Otherwise additivity
applies to \(i,m,l\), and the adjacent inverse cancels the last crossing.
At the end, another additive step passes from the label reached by the
gallery to the prescribed label \(k\) with the same chamber.

## Smooth operators

`SmoothModel.RegularSystem` uses normalized smooth induction with a
parabolic pair, inducing representation and twist map for each label.
Each pair of labels has a meromorphically tested operator family on a common
parameter space, with its own regular domain containing all imaginary
twists. The operators must be continuous on smooth sections on that domain.

`product_imaginary` uses the chamber argument at each imaginary twist,
assuming additivity and the adjacent inverse there. `product` extends to
the intersection of the three relevant domains. It uses admissibility at
the middle label for `Tested.comp_meromorphic` and unitarity at the source
for `Tested.eq_of_imaginary`. The regularity domains of intermediate gallery
steps impose no further restrictions on that intersection.

Given the identity on the diagonal for imaginary twists, `identity` and
`inverse` compare directly with the identity family, whose fixed-picture
coefficients are constant by flat transport. For the inverse, regularity of
only the two opposite families is needed at the point of specialization.
These deductions isolate the gallery and continuation arguments from the
geometric realization of labels and the integral and scalar identities
needed for the two local hypotheses.
