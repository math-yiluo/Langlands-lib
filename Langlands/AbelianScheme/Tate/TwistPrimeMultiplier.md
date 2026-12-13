# Local multiplier of the full Tate twist

For an automorphism of the finite étale fibre functor, `HasTwistExponent`
means that on roots of unity of order dividing $p^n$ the action is the
$q$-th power map for every $n$. The Tate twist uses additive notation,
so the equation is multiplication by the natural number $q$.

Suppose the point field is algebraically closed of characteristic zero
and monodromy on the full rational section twist acts by a finite adele
$a$. Then `local_multiplier_of_twistExponent` identifies its component
at the rational place corresponding to $p$ with $q$.

The proof first passes the finite-level equations through the inverse
limit by evaluation at each level, then extends scalars on pure tensors.
The canonical section equivalence carries the adelic action to the twist
over the point field. By rank one, the rational prime twist has a nonzero
vector. The splitting into prime and away parts lifts it to the full twist.
Projection commutes with monodromy and takes the adelic scalar to its
$p$-adic value. Cancelling the nonzero vector equates this value to $q$,
and injectivity of the completion comparison gives the assertion.
