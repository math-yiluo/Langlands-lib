# Proof of the stable and rational change formulas

With the [torus correspondence](../TransferFactor/ToralRelativeStatements.md) in the geometric datum, the rational calculation applies the normalized orbit change. The result therefore uses the same two characters as the multiplier of that datum.

`factorLaws` proves [FactorLawsStatement](FactorLaws.md). The proof uses `AlongOrbits` throughout the comparison of relative products and uses the additional torus normalization for the rational conclusions.

For corresponding root terms, transport the argument of the character across the field isomorphism. It preserves the two branches of `rootArgument`, including the power of the dual norm. The compatibility of the characters and reindexing the finite product give equality of the second terms. The splitting terms agree by hypothesis.

Transitivity forces the diagonal third pairing to equal its square, hence to equal one. Apply `orbitChange` to the comparison with this diagonal pairing. Independence of the representative of the source invariant permits the use of the prescribed cycle. Substituting the resulting third pairing and cancelling the other two terms gives the desired relative formula in each convention.

For a raw factor, `raw` gives transitivity and `covariance` converts the relative formula into the equality of values, taking care of the discriminant and matching support. Setting the auxiliary point equal to one gives stable variation on the source side alone.

On a rational conjugate, `sourceInvariant` gives a cycle and the normalized comparison in `orbitChange` evaluates its contribution to the ratio. Apply `covariance` for raw factors and for factors on matching pairs, using `absolute` for transitivity in the latter case. Finally, a rational stabilizer and the identity can use the very same geometric cycle. Equating their normalized evaluations and cancelling the auxiliary character yields triviality of the twisting character there.
