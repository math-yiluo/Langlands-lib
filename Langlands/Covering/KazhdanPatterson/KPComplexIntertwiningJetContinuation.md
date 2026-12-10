# Complex intertwining continuation on compact right-variable jets

`KPComplexIntertwiningJetContinuationStatement` treats a family of complex
principal-series sections with an auxiliary variable in a real normed space.
On the unitary subgroup, the family is given by a fixed smooth function of the
auxiliary variable and the matrix entries. The function is supported in a
fixed compact set in the auxiliary variable. For every Weyl permutation and
finite order, there is a holomorphic family of jets on its strip. The point
values on the convergence region are the intertwining integral at the
identity multiplied by the reciprocal gamma product.

The proof inducts on the inversion count. For the identity permutation the
jet is constant and comes from the fixed profile evaluated at the identity
matrix. For a length-additive adjacent-swap step, the unitary angle block
acts by right multiplication in the matrix variable. Its unitarity follows
from the sine and cosine identity and the unit norm of the angular phase.
A smooth cutoff equal to one on the chart rectangle gives the new compact
support. The induction hypothesis supplies a jet of order `3 + q` on the
product of the two supports, and `kpComplexIntertwiningJetStep` produces the
order-`q` jet for the full permutation.

The adjacent-swap integral and reciprocal factors come from the complex case
of Kazhdan–Patterson, *Metaplectic forms* (1984), §I.6. The induction keeps a
finite number of derivatives in the auxiliary variables at each step.
