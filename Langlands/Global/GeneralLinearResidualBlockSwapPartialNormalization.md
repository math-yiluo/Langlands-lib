# Partial Rankin–Selberg normalization of block-swap evaluations

Let \(L\) satisfy `IsPartialPairLFunction` for two cuspidal spectral
presentations \(D,D'\) over a number field with compact additive adele
quotient. The presentations are spherical outside the finite set \(S\)
used in the Euler product. In the block-swap application \(D'\) presents
the contragredient of the second inducing block.

`exists_partialBlockSwapScalar_eq_div` identifies
`partialBlockSwapScalar D D' hD hD'` with \(L(z)/L(z+1)\) on a right
half-plane on which both values of \(L\) are nonzero. Uniqueness of the
convergent Euler product identifies each value of \(L\). The nonvanishing
bound follows from `exists_partialEulerProduct_ne_zero`, and both bounds
apply at \(z+1\) whenever they apply at \(z\).

`partialNormalizedBlockSwapValue L M` is the pointwise quotient
\(M(z)/(L(z)/L(z+1))\) of a scalar block-swap evaluation \(M\).
It is meromorphic when \(L\) and \(M\) are meromorphic.
`exists_partialNormalizedBlockSwapValue_eq` assumes that \(M\) factors
as `partialBlockSwapScalar` times a function \(R\) on a right half-plane.
On the intersection with the nonvanishing half-plane, cancellation gives
`partialNormalizedBlockSwapValue L M z = R z`.
`partialNormalizedBlockSwapValue_meromorphicEq` assumes that \(M\) and
\(R\) are meromorphic and gives equality of their indicated normalized
and remaining factors as punctured germs at every complex parameter.
The proof uses the meromorphic identity theorem
`eq_on_halfplane_meromorphicEq`.

## Origin

The scalar for an elementary symmetry is the pair ratio in Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
§I.1, p. 607. The global normalization in §II.1, pp. 643–644, takes a
product of the local factors (`moeglin-waldspurger-1989-residual-spectrum`).
The quotient here removes the partial scalar supported on the finite
places outside \(S\). The germ comparison follows from the
right-half-plane factorization and uniqueness of meromorphic
continuation.
