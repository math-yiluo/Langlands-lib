# Nonnegative twisted orbital integrals of double cosets

`twistedDoubleCosetNonnegative` proves that the twisted orbital
integral of the characteristic function of a compact open double
coset equals the complexification of its nonnegative real part.
The measure on the twisted centralizer quotient is arbitrary.

The proof uses `LevelHecke.heckeElement_apply` to check that the
real-valued version of the test takes values zero and one.
Quotient induction identifies its complexification with the
descended complex test. Mathlib's `integral_complex_ofReal` commutes
complexification with the Bochner integral, and `integral_nonneg`
applies to the descended real test.

This is a consequence of the double coset description of the test
in the point count of Kottwitz, *Invent. Math.* **108** (1992),
equation (5.1). For `TestDatum.phi`, the compact open subgroup is
the extension level and the coset label is `TestDatum.representative`.
