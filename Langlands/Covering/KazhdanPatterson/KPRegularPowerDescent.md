# Rational powers on the regular semisimple locus

`kpRegularPowers K n r` is the set of regular semisimple elements of $\mathrm{GL}_r(K)$ which are $n$th powers in that group. This construction extends the descent argument of `KPTracePowerDescent` from irreducible to arbitrary separable characteristic polynomials. The two criteria below are derived for use in comparing rational classes.

## Local criterion

Suppose $K$ is a number field containing a primitive $n$th root of unity and $n>0$. A regular semisimple matrix $g$ is an $n$th power over $K$ if and only if it is one at almost all finite places. Base change gives one implication. For the other, the characteristic polynomial algebra is finite étale by `regularMatrixCentralizerAlgebra`. Write it as a product of finite separable field extensions $E_i$ of $K$. Its tautological root is a unit, with components $a_i$.

Each $a_i$ satisfies the characteristic polynomial of $g$. The local calculation `root_pow_at_place` gives an $n$th root of $a_i$ at each finite place of $E_i$ over a place where $g$ has a root. This excludes only finitely many places. Each $E_i$ still contains a primitive $n$th root of unity, so the local-global theorem for unit powers gives a root in $E_i$. The tuple of roots gives a unit of the characteristic polynomial algebra whose $n$th power is the tautological root. Evaluation at $g$ gives the desired invertible matrix.

## Good rational lifts

For `KPTraceCoverData` in rank $r>1$ under `KPMezoAssumptionOne n r c`, membership in `kpRegularPowers` is equivalent to regular semisimplicity and goodness of the rational lift. Goodness means that every lift of an element centralizing the projection commutes with the given lift.

For the forward direction `good_central_mul_rational_pow` applies with central factor one. In the other direction, `exists_local_power_of_good` with `kpGoodRegularSupport` writes the local matrix as a central scalar times an $n$th power. The scalar raised to $r-1+2rc$ is an $n$th power. This exponent is coprime to $n$ by the full rank hypothesis, so `exists_pow_eq_zpow_iff` supplies an $n$th root of the scalar itself. Absorb it into the local matrix root, transport to the adic completion and use the local criterion.
