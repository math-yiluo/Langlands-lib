# A divisibility bound for the toral Jacobian

For a toral presentation $F$ over a field $k$, `TameJacobianBound F` says that in
every integral basis of the character lattice the square of the Jacobian
determinant divides the product of all root forms in the polynomial ring.
`tameJacobianBound_of_unit` proves this for a reduced root datum when the
order of the Weyl group is invertible in $k$.

This is a one-sided variant of the Jacobian calculation in
`Langlands.Ngo.ToralJacobianProof`. The argument uses `RootFactors.of_unit` to
obtain prime root forms whose only associates among root forms are the same
and the opposite root. Since the order of every Weyl element is invertible,
`toral_root_mem_of_order_unit` gives the fixed-point ideal condition used in
`ToralWeyl.regular` and `ToralWeyl.faithful`.

Work in the toral algebra, with unique factorization transported along the
coordinate isomorphism. The determinant of the gradient rows is nonzero
by regularity at the zero prime. At any prime divisor of the determinant,
regularity implies that some root form belongs to the prime. This form is
associate to the divisor. The simplicity estimate `ToralWeyl.simple` then
bounds its multiplicity in the determinant by one. Its square divides the
root product by pairing the root with its negative, as in `root_sq_dvd` of
[ToralJacobianProof](../../Ngo/ToralJacobianProof.md). Comparing prime
multiplicities gives the divisibility, and `ToralWeyl.rows_det` carries the
result to the chosen polynomial coordinates.
