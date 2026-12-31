# Semisimple weights and component orders on simultaneous classes

Arthur's *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), (2.4), pp. 27–28, uses a semisimple
indicator and the stabilizer of the unipotent class in the rational
component group. This module derives functions on `SimultaneousClass` for
these two quantities. The central-unit denominator enters in (2.6), p. 30.
The regrouped sums in *A stable trace formula II. Global descent*
(`arthur-stable-trace-formula-II`), (1.4), pp. 12–13, and (2.8), p. 25,
divide by the order of the entire group of rational components in the
quotient. `componentOrder` records the source stabilizer in I (2.4).

For `invariantWeight_centralUnit`, multiplying by a rational central
unit leaves the image in the quotient unchanged. `CentralQuotient.isElliptic_iff`
therefore identifies the two ellipticity tests. Outside $S$, multiplying
by the unit preserves membership in the levels after conjugation by each
fixed adelic element. Combining this with invariance under rational
conjugation proves `SameRationalClass.weight_eq`. This uses no
hyperspecial hypothesis and tests the source semisimple element.

`SimultaneousClass.weight` is the resulting complex indicator. Every
nonzero value equals one. `SimultaneousClass.componentOrder` is the order
of the rational component stabilizer of the local unipotent class. It is
well defined by `SameRationalClass.stabilizer_card` and has nonzero
complex image by finiteness and the identity element. The order of the
stabilizer among central units is the separate function `unitOrder`.
