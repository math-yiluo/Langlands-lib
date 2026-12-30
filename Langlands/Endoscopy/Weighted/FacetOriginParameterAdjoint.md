# Adjoint derivatives in tame coordinates

Let $X$ be the geometric image of the model tangent $W$. The model's Lie
lattice condition gives the integral bound on $X$. For a linear functional
$\ell$ and a vector $Y$, `ad_jet` transports the calculation in
`jet_adjoint` from the group after base change to the geometric Lie
algebra of the original group. The two Lie algebras are identified by
an equivalence preserving adjoint actions and brackets.

Test the function $p\mapsto\ell(\operatorname{Ad}(\operatorname{move}(p))Y)$.
On applying it to $\sigma\operatorname{source}(p)$, the argument of the
adjoint action has the form $u\sigma(p)r^{-1}$, with $u,r$ independent
of $p$. Absorb $u$ and $r^{-1}$ into the functional and the vector.
Naturality of the adjoint action moves the Galois action onto these
data. In particular the new functional after applying $\sigma^{-1}$ on
values is linear, so `ad_jet` again applies. This proves `ad_twist`.

Take $\ell$ to be a chart coordinate and $Y$ integral and fixed by the
chosen subgroup. Integrality follows from `move_integral` and the model's
adjoint criterion. The coordinate transforms by Galois on coefficients,
and `Fixed.ad_move` therefore gives equivariance of the test function.
Now `test_jet` gives reduction to zero for
$\ell([X,\operatorname{Ad}(s)Y])$ at the generic point of the section $s$.
This is linear in $Y$, so `test_fixed` gives the same conclusion for
every integral $Y$. Applying it to the inverse adjoint translate, which
is integral by the model criterion, removes the factor $\operatorname{Ad}(s)$.
`adjoint_small` applies the result to the toral and root coordinates.
