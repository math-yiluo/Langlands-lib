# The compact average of the inverse Weyl denominator

`Langlands.RealReductive.WeylDiscriminantCompactAverageStatement` states
that for a real reductive group of inner type, Iwasawa coordinates `d`
and Haar measure `μ` on the norm-one group `⁰G`, there exists `C ≥ 0` with

\[
  \int_K |D(xk)|^{-1/2}\,dk \le C\,\Xi(x)
  \qquad \text{for }\mu\text{-almost every }x\in{}^0G.
\]

Here `K = R.maximalCompact` carries Haar probability, `D` is the Weyl
discriminant of `R` and `Ξ` is `RealReductiveGroup.sphericalXi d`.
The reciprocal is taken in the extended nonnegative reals. At a singular
point the integrand is infinite. Thus the bound includes nullity of the
singular set on almost every compact translate. Averaging the estimate
against a nonnegative right `K`-invariant function `f` and using Haar
invariance bounds the integral of `f |D|^{-1/2}` by `C ∫ f Ξ`.

## Derivation and scope

Harish-Chandra, *Two theorems on semi-simple Lie groups* (1966), §18,
Theorem 4 and Lemma 35, printed pp. 109–110, gives the compact average
bound for an individual Cartan piece in his connected acceptable setting
with compact `K`. The density there is supported on the regular conjugates
of the Cartan and on that set is the inverse square root of the modulus of
`det(1 − Ad h)` on the quotient by its Cartan algebra. This determinant is
the first nonzero coefficient of `det((1+t)I − Ad h)` at a regular point,
since the Cartan block contributes just a power of `t`. Summing the
bounds over finitely many Cartan representatives gives the estimate for
the full regular locus. Haar nullity of the singular set, translation
invariance and Tonelli allow the extended reciprocal
on the singular set. The averaged estimate is used
in Harish-Chandra, *Discrete series for semisimple Lie groups II* (1966),
Lemma 25, printed p. 35, together with the square integrability estimate
with a length weight.

The statement includes the transfer to `⁰G` for all groups of inner type.
In particular the argument for the conjugates of a Cartan has to cover
regular elements outside the identity component. The induction on the
Levi subgroup and the separate compact Cartan case in *Two theorems*,
printed pp. 110–112, explain the two cases of the source proof. The
connected result alone gives no estimate on another component. The
spherical function and discriminant in the displayed bound are evaluated
in the original group. This module states the derived estimate without
proving those transfers.

* *Two theorems on semi-simple Lie groups*, source
  `provided-3315156dfd5120bb69df4005d1cb66c074532e8f8ab3cd2459c5990658370e91`, SHA-256
  `aff3875a87ea64bb7acc14aab723ba8fe665b79ad89ef19ecf90e0445a9cce2c`.
* *Discrete series for semisimple Lie groups II*, source
  `harish-chandra-1966-discrete-series-ii`, SHA-256
  `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`.
