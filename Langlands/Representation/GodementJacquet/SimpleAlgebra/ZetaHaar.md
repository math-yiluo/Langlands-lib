# Additive and multiplicative Haar measures for simple algebra zeta integrals

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaHaar`
constructs the multiplicative measure on `Bˣ` from an additive Haar measure `μ`
on a finite-dimensional algebra `B` over a finite extension of `ℚ_p`. It uses
the module topology on `B` and the Borel σ-algebras on `B` and `Bˣ`.

The additive modulus of multiplication by a unit `g` is the normalized absolute
value of the regular norm of `g`. The proof compares determinant scaling for
the linear map `x ↦ g x` with the normalized scalar scaling on the ground
field. Equality of moduli can be tested on a compact neighborhood of positive
finite measure. The definition `simpleHaarDensity` evaluates this modulus at
the inverse unit, and `simpleUnitHaar` gives this density to `μ` in additive
unit coordinates. The theorem `simpleUnitHaar_isHaarMeasure` applies the
general unit Haar density theorem. For simple `B` the resulting Haar measure
also has right invariance by the trace pairing proof of unit group
unimodularity.

If `B` is central simple of dimension `n²` and `f` vanishes off the units,
`integrable_simpleZetaIntegrand_iff` and `simpleZetaIntegral_eq_unitIntegral`
identify absolute convergence and the integral with the multiplicative
Mellin integral of `Φ(g) f(g) |ν(g)|^s`. On units the density is the
weight at exponent `−n`, so it shifts `s` to `s − n`. Integration in the
open unit coordinates is restriction of the additive integral. The integrand
is zero on the complement, so that restriction gives the full additive value.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, §3, printed p. 29, and the proof of
Proposition 4.4(3), printed p. 51, give `d^×x = |ν(x)|^(−n) dx` and use it to
pass from the multiplicative zeta integral to additive Fourier integration.
The exact density here uses the equality of the regular norm with the `n`-th
power of the reduced norm.
