# Finite sums of translations

`translationSum x a` sends a function $T$ on a monoid to the function
$g\mapsto\sum_i a_i T(g x_i)$. For a class function in the sense that
$T(uv)=T(vu)$, evaluating a composition of two such operators at the
identity gives the same answer in either order. This follows by interchanging
the two finite sums.

In prime characteristic $p$, assume also $T(g)^p=T(g)$. Then applying the
same operator $p$ times and evaluating at the identity gives
$$(\sum_i a_i T(x_i^p))^p.$$

Expand the iterate as a sum over words by splitting off the first letter.
Rotation preserves each summand because the weights commute and $T$ is a
class function. The cyclic sum identity `sum_cyclic_eq_sum_constant` from
`CocentreFrobenius` leaves only constant words. Their sum has the required
form by additivity of Frobenius and its action on the values of $T$.
