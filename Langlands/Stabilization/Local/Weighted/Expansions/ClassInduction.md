# Induction of a scalar logarithmic class sum

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.10, pp. 297–299, expand an induced orbital integral into normalized
orbital generators. `ClassInductionStatement` isolates the scalar multiplying
one such generator in (2) on p. 297. It gives the calculation at the top
of p. 299 before the sum over the induced orbits is reassembled.

Write $r$ for restriction from $A_R$ to $A_M$ and let $J$ be an integral
lattice of upper roots. With $b_M$ and $b_R$ the signed Gram volumes
`basisWeight` of the two systems of orbit vectors, the formula is

$$
\operatorname{classSum}_{J}(b_M)(a)
=\sum_L\ \sum_{rJ'=J}d_R^G(M,L)
   \operatorname{classSum}_{J'}^L(b_R)(a).
$$

The right hand argument is the image of $a$ under `torusMap D.M`.
`D.levis` retains the intersections of root kernels with nonzero descent
factor. `D.above L J` selects the classes $J'$ and has at most one
element for each such $L$. An empty sum contributes zero. These conventions
use the pairing-one coroots of p. 297 and the sign of II.3.2(5).

`OrbitProjection` states the coroot and basis conditions and the
projection of orbit vectors from II.1.7(11), used on p. 298. It concerns
one pair of orbits. The scalar formula assumes this relation and does
not establish it for a given group. For the variant at the end of p. 299
the roots have a common positive denominator $N$ and the lattices are
in numerator coordinates. The formula then holds near one, where the
local rational characters are evaluated. For integral roots the total
representatives satisfy the equality pointwise, using Lean's value of
the logarithm at zero. In particular the equality holds in general
position, independently of that convention.
