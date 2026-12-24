# Cancellation of inversions in the multiplication law of a common cycle

The common action in the comparison of Mœglin–Waldspurger I.6.3(13)
requires a cocycle in a complex enlarged by signed coordinates.
`TorusEnlargement.fill` uses the unit auxiliary point. The auxiliary
cochain is then forced to be the right term of the triangular action
at the original point $v$. The original point equation implies the
auxiliary cocycle equation because the right term kills the differential.
This gives `fill_cycle_iff`.

For signed coordinates, the extra factor in the multiplication law
for $x(gh)$ is `cancelled v g h`. It is the product of
$\lambda_i(\alpha_i(v))^{-1}$ over the positive representatives $i$
inverted by $g$ for which the positive representative of $g^{-1}i$ is
inverted by $h$. Here $\lambda_i$ and $\alpha_i$ are the two coordinate
maps with their prescribed multiplicities. The proof evaluates the
left term at the auxiliary cochain for $h$. The change of sign in the
root transformation gives the evaluation at $gh(v)$, which the point
equation allows one to replace by the evaluation at $v$.

`cycle_iff` keeps the original regularity condition and imposes none
on the auxiliary cochain. For a normalized original cochain the
multiplication test need only use monoid generators as right factors.
Indeed the right factors satisfying the ordinary cocycle equation for
the filled cochain form a submonoid. `cancelled_none` and
`cancelled_single` compute the test when the generator has zero or one
inversion.
