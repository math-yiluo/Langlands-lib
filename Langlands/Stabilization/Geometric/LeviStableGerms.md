# Product germs on the stable height quotient

The passage to global stable evaluations in Arthur, *A stable trace
formula III*, §3, pp. 39–41, motivates the following construction of
a functional from local geometric coordinates. It applies to a group
with a single component and to the measured regular rows obtained
from local coverage with a consistent choice of indices and local
normalization factors.

Let \(L_i\) be filters on the labels of the local rows. Each label is
a global regular stable class, used only through its projection at
\(i\). `eventually_meetsHeight` gives a sufficient condition for the
product filter to lie eventually in the domain of recombination. Fix
one point of the central height domain. At each place require eventually
one measured term of the row in the indicated component and at the
local height of this point modulo the centre. These selected terms
assemble into a point of the domain by the height sum formula.

On the stable Hecke quotient, `stableTable` reads regular stable sums
at the recombined classes, scaled by the class factors \(a_\delta\).
It extends by zero at tuples outside the domain of recombination.
Given local linear coordinates \(P_i\) and an index \(j_i\) at each
place, assume evaluation at \(j_i\) depends only on the germ of the
regular rows at \(L_i\). `stableProductGerm` applies the measured
tensor of those germ functionals to the germ of `stableTable` at
\(\prod_i L_i\). The congruence theorem proves that equality of
unscaled regular stable sums eventually at the recombined classes
suffices for equality of the resulting evaluations.

For the single-place span, assume the splitting and central conditions,
the factorization of the ratio of measured and basis normalizations
as \(a_\delta\) times the product of the local factors, and eventual
membership in the recombination domain. `stableTable_germ` uses the
mixed row formula there. Applying the tensor functional and the
measured germ theorem on the span gives `stableProductGerm_apply`.
Thus evaluation of the stable restriction is `distributionProduct`
of the specified coordinates on the full row table.
`stableProductGerm_output` gives this equality directly for maps
with the linear representatives in the stable epsilon construction.

This defines an algebraic functional using a choice of extension
on germs. Its values on the indicated representatives follow from
the product formula. No uniqueness on the entire quotient or
identification with a separately specified stable basis element is
asserted.
