# Comparison data for the endoscopic restriction formula

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
III.1.4, pp. 318–320, compare the sum over ambient data with the sum for
the class subsystem $G_J$. `EndoscopicRestriction` gives the comparison
data for the formula of II.3.8, pp. 293–294, in `EndoscopicRow`. These
rows use the ordinary nonexceptional sum. The quasi-split identity
convention of `rhoIdentityJ` is a separate recursion.

`R` and `T` have the same Levi transfer, auxiliary coordinates, isogeny
and denominator. The class $J$ occurs in the original row `R`. The root
set for `T` is its restriction to $J$ at the same rank. The inclusions
`logs` and `ann` define `map` on the two ambient coefficient spaces by
including the logarithmic factor and projecting the induction quotient.

The summation indices `Slots` consist of a parameter and a primed class
above $J$. The parameter projection is given on these contributing pairs.
For each such pair the new primed root set is obtained by restricting the
old one to the indicated primed lattice, with the corresponding inclusion
of primed orbital annihilators. The identification of the root systems
uses the geometric input of III.1.4(3). The projection already supplies a
contributing pair downstairs. Uniqueness of the class over $J$ will then
identify the two primed classes.

In common fixed-center coordinates, `Z` and `ZJ` are the original and
restricted centers, with $Z\le Z_J$ of finite index. `P` and `Q` are the
centers of the endoscopic groups in the respective sums. `upper` and
`lower` give their inclusions and identify the denominator indices of the
matrix weights. `ClassFibres` fixes representatives of the contributing
parameters with the coset compatibility, distinctness and completeness
needed for projection. A common translate of the parameters may be
absorbed into the choice of representatives.

`factor` is the reciprocal relative index of the endoscopic centers.
`StableComparison` assumes III.1.2(i) in the ordinary induction quotient of
the primed Levi for each contributing pair. It is stated for every proof
of the inclusion of the primed logarithmic spaces. The inclusion follows
from the root restriction and equality of primed classes. Both rows use
stable lifts in `EndoscopicRow.smaller`. Their transfer and the pullback
of their logarithmic factors are the operations in `transferTerm`.
`SameWeights` identifies the ordinary orbital basis vectors and the
weights on bases of $J$ as in II.3.3(i), pp. 282–283.
