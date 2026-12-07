# The tangent to an idempotent torus in a similitude group

The unit `1 + (u − 1)P` acts by the scalar `u` on the idempotent part
`P`. Multiplication of these expressions reproduces multiplication of
the scalars. Suppose `P` commutes with its image under the involution.
Pair its unit with the unit of parameter `u⁻¹` on the involution image.
The two units commute, and the involution takes their product to its
inverse. This gives a point of multiplier one, naturally in the
coefficient algebra.

The universal unit in the Laurent polynomial ring gives a point for the
entire curve. Let `S` be a field that is an algebra over the field `k`,
and let `P` be an idempotent of `S ⊗ A` that commutes with its image under
the involution. Then `exists_laurentEval_pairedIdempotent` gives, for each
`S`-linear functional `ℓ` on `S ⊗ W` and each vector `x`, a Laurent
polynomial over `S` whose value at every unit `u` of `S` is `ℓ` of the
action of the paired point of parameter `u` on `x`. The polynomial is the
`ℓ`-coefficient of the universal point applied to `x`. Its values follow
from naturality of the representation under evaluation at `u`.

Over an infinite field, if the scalar points act on a
vector by `u^m` for an integer `m`, naturality and separation of
Laurent polynomials by evaluation at units force every
scalar action coefficient to be the corresponding multiple of `T^m`.
Substitution of `1 + ε` gives the tangent `P − σ(P)` and sends the weight
to `1 + mε`. Taking the infinitesimal component yields the tangent action
by the scalar `m`.

Conversely, suppose precomposition with the tangent action sends a
nonzero linear functional to a scalar multiple of itself. Choose a vector
on which the functional is nonzero and use it to form a scalar coefficient
of the universal Laurent point. Evaluation at the unit parameter gives
the original functional value, so this Laurent polynomial is nonzero.
Substituting `u(1 + ε)` multiplies the degree-`m` term by `m` in the
infinitesimal component. The product law for the paired points and
naturality of the representation identify the same component with the
eigenvalue times the original coefficient at `u`. Separation by
evaluation and cancellation at a nonzero Laurent coefficient identify
the eigenvalue with the corresponding integer degree.

In characteristic zero, `apply_act_pairedIdempotentPoint_of_tangentDifferential`
uses the same Laurent calculation for an arbitrary vector. If the
eigenvalue is \(m\), comparing coefficients at degree \(j\) gives
\((j-m)p_j=0\). Thus the Laurent action coefficient has only the term
of degree \(m\). Its value at \(1\) is the original functional value, so
evaluation at a unit \(u\) multiplies that value by \(u^m\).
