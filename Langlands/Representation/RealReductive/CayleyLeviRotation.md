# Rotating compact Weyl representatives into the Levi

Let $H$ be the split coroot, $E$ the positive vector of the real root
triple, $F=E^\dagger$, and $N=E-F$ the compact normal.
`exists_wallLeviWeylMap_representative` realizes every restricted inverse
Weyl action in `CayleyLeviSum` by inverse conjugation by a compact element
of the norm-one Levi. The element may belong to any connected component.

The calculation uses the rank-one Lie brackets and the one-dimensionality
of Cartan root spaces. `wallPlaneVector` is $H+a(E+F)$ in the
complexification. The choices $a=i,-i$ give vectors for the inverse Cayley
root and its negative. If a compact Weyl index preserves the normal line,
its representative $g$ sends the first vector to $c$ times one of these
vectors for some nonzero $c$. This follows by transporting the root and
applying `finrank_cartanRootSpace_eq_one`.

Set $t=-\arg(c)/2$. The factor $\exp(tN)$ acts on the first vector by
$\exp(2it)$, so $g\exp(tN)$ sends $H$ to $|c|H$ by taking real parts.
The invariant trace form is positive on $H$, forcing $|c|=1$. Fixing $H$
puts the product in the Levi by `mem_levi_iff_adjoint_coroot`. Both factors
are compact, so all continuous real characters of the Levi square to one
on the product. This proves `exists_wall_rotation`.

The rotation centralizes the inverse Cayley Cartan. Consequently the
product has the same action there as $g$. Restriction along the Levi
embedding gives the asserted action on the Levi Cartan by
`wallLeviTangent_weylMap`.
