# Proof of cancellation for the isolated stable class sum

`keySum` proves [the cancellation criterion](KeySum.md) `KeySum.Statement`,
the calculation following (1) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.7, printed p. 1240, using the finite multipliers in X.3.5,
pp. 1164–1165.

## Agreement on the selected classes

Let \(x\) be the chosen class in \(T\). In the notation of the
statement, `Isolated.common` and `Isolated.detected` give
\[
 C_j = \Big(\prod_v b_{jv}\Big)\Big(\prod_i c_{ji}\Big) = C_x \ne 0
 \qquad (j\in T).
\]
Thus every ordinary orbital integral \(b_{jv}\) at infinity and every
finite constant term evaluation \(c_{ji}\) on \(T\) is nonzero.
At a finite place \(i\), take the multiplier \(\epsilon_{xi}\) of the
chosen representative. In `transport`, `PadicKey.Covariance`
transports its multiplication identity to the second auxiliary
representative by central translation and geometric conjugacy or by
a normalized transition. For the identical representative no transport
is needed. By `Key s`, the defect of the second representative is
also \(\epsilon_{ji} c_{ji}\). In `agree` we cancel \(c_{ji}\) to get
\(\epsilon_{ji}=\epsilon_{xi}\). At an infinite place the assumed cross
product identity gives \(d_{jv}/b_{jv}=d_{xv}/b_{xv}\) since both
denominators are nonzero.

## Restriction and factorization

For every class, `term` uses `FiniteEpsilon.Statement` with
`AlmostAuxiliaryRestriction` and `Key s` to
evaluate the finite tensor of constant terms and the sum of the
tensors with one changed factor. The latter gives the product of the
finite constant terms times the sum of finite multipliers. Thus a
single vanishing finite constant term kills both contributions, which
restricts the sum to the selected set.

For each surviving term, `arch` factors the infinite product by isolating
the ordinary factor at the changed place. Multiplication by the
corresponding ratio restores the changed orbital integral. Summing
over the infinite places gives the ordinary product times the sum of
the ratios. Combining both contributions and using the equalities
already proved gives
\[
 P.\mathrm{expansion}.\mathrm{sum}(f)
 = \left(\sum_i \epsilon_{xi}+\sum_v \frac{d_{xv}}{b_{xv}}\right)
   C_x \sum_{j\in T} a_j O_j .
\]

The remaining sum of weighted outside integrals is nonzero by
`OutsideUnits.Statement`, applied with `UnitMass.Statement` and
`SourceStabilityLaws`. All selected weights are nonnegative and all
selected outside products satisfy the restriction hypothesis. The
chosen point is unramified outside the level and has positive weight.
Cancelling this coefficient and \(C_x\) proves that the expansion
vanishes exactly when `P.balance s x` vanishes.

The criterion assumes isolation. Constructing the tests, identifying
the ratios at infinity with transferred multipliers and proving
vanishing by the global trace identity are separate steps.

The cited edition is `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
