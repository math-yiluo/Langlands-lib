# Weyl products on the imaginary axis

In the diagram of AGIKMS, Theorem 6.5.1, Steps 1–2 (pp. 114–115), the two
paths around the upper rectangle use six operators. `WeylSystemOn.four`
constructs their four compatible binary products in a single Weyl system.
The reordering, long operator and lower horizontal arrow have Weyl elements
$w_2,w_1,u$ respectively. The top element is $w_2^{-1}u w_2$. The last
two products end at the same element because
\[
 w_1\bigl(w_2(w_2^{-1}u w_2)\bigr)=u(w_1w_2)
\]
when $u$ commutes with $w_1$. The proof uses the system's product property
four times. After transport along this identity the two witnesses of
availability are equal by proof irrelevance, giving one common direct value.

`Mixed.UpperSeries.MatrixFactors` records rational presentations of the
six arrows in common block coordinates. Each denominator carries its
inversion data for the two relevant orders. The five arrows above the
dotted arrow require regularity at the marked point. For the dotted
arrow, the bottom inversion calculation in `MixedInversions` isolates
the possible Euler factors. `presentation` constructs the resulting
mixed presentations, and `denominator_eq` identifies the product of the
six denominators with the common regular factor times the Euler factors.

`Imaginary` requires the six representations in one Weyl system at each
purely imaginary parameter away from the zeros of the product and an
additional exceptional function. `products` applies the Weyl calculation
there. Construction of these systems, nontriviality of the exceptional
function and specialization at the mark are separate inputs or steps.
