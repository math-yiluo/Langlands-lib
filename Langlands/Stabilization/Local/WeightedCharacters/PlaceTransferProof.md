# Multiplicity cancellation on the height fibre

`placeTransfer` proves `PlaceTransferStatement`. The calculation follows
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.4.5(i), proof of (8), p. 689, as invoked for X.4.7, (2), p. 1199. The
module imports only the statement module
`Langlands.Stabilization.Local.WeightedCharacters.PlaceTransfer`.

## Kernel counts

For a composite $g f$ with $f$ surjective, restrict $f$ to the kernel of the
composite. The resulting surjection onto $\ker g$ has kernel equivalent to
$\ker f$. This gives the product formula
$|\ker(g f)| = |\ker f|\,|\ker g|$ (`compositeKernel`). A second
equivalence identifies the kernel of a product map `MonoidHom.piMap` with the
product of the kernels (`productKernel`). These two steps adapt the argument
in `Langlands.Stabilization.Descent.NonstandardSplittingProof` to maps with
distinct source and target groups at each place.

For fixed $s$, apply these counts to both paths of the square `square`,
using the surjectivity of $q$ (`onto`) and of $r_s$ (`surj`). This gives
(`kernel_id`)
$$
 |\ker q|\prod_v |\ker r_{v,q(s)_v}| = |\ker r_s|\,|\ker q'_s|.
$$

## Weights and the first clause

The weight `Elliptic.weight` is `Coefficient.iLevi`, which for an elliptic
upper datum is the quotient of the lower barred centre order by the upper one.
The identity `order` (upper order $= |\ker r_s|\cdot$ lower order) and the
nonzero barred order `finiteOrder` of each elliptic datum therefore make each
$|\ker r_s|$ nonzero (`kernel_ne`) and identify its reciprocal with the
weight (`weight`); the same holds at every place.

The first clause (`kernel_weight`) follows. Lifting a tuple first through the
local $r_v$ and then through $q$, and applying the square, proves the
surjectivity of $q'_s$. The left side of the kernel identity is nonzero,
since $\ker q$ is finite (`finite`) and each local $|\ker r_{v,q(s)_v}|$ is
nonzero. Hence $|\ker q'_s|$ is nonzero, and since `Nat.card` vanishes on
infinite types, $\ker q'_s$ is finite. Taking reciprocals in the kernel
identity gives
$i(s)\,e_s(1) = |\ker q|^{-1}\prod_v i_v(q(s)_v)$.

## Counting the lifts

Given a tuple $t$ of supported local translates, choose a lift $b$ under $q$
(`onto`). Right multiplication by $b$ is a bijection from $\ker q$ onto the
fibre of the projection `PlaceTransfer.project` over $t$; that its image
lies in the global support is the inverse-image condition `support`
(`fibre`).

## The product formula

Write $e_s(d) = e_s(1)\,d$. By the first clause each term
$i(s)\,e_s(d)\prod_v f_v(q(s)_v)$ equals
$|\ker q|^{-1}\,d\prod_v i_v(q(s)_v) f_v(q(s)_v)$. Group the global sum by
`PlaceTransfer.project` (`Finset.sum_fiberwise`). Each fibre has $|\ker q|$
elements, which cancels the factor $|\ker q|^{-1}$, and the remaining sum
over tuples is the expansion of the product of the local sums by
`Fintype.prod_sum` (`factor`).

## Integration over the height fibre

Each term $i(s)\,e_s(a)\prod_v f_v(y)(q(s)_v)$ is integrable as a constant
multiple of an integrable function. For $d = 1$ the product formula writes
$\prod_v \sum_{t_v} i_v(t_v) f_v(y)(t_v)$ pointwise as the finite sum of
these terms, which is integrable by `MeasureTheory.integrable_finsetSum`.
For general $d$, move the factor $d$ inside the integral of the product of
the local sums, rewrite the integrand by the product formula, and interchange
the finite sum and the constants with the integral using
`MeasureTheory.integral_finsetSum` and `MeasureTheory.integral_const_mul`.
