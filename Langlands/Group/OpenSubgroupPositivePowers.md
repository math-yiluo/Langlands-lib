# Positive powers in open subgroups of polynomial matrix groups

`positivePower_mem_openSubgroup` places the positive real powers of a
positive definite element of a polynomial matrix group in every open
subgroup of that group. Borel obtains the path of powers inside the
algebraic group by interpolation in §6.3, printed p. 43, of *Lie Groups
and Linear Algebraic Groups, I. Complex and Real Groups*
(`borel-lie-groups-linear-algebraic-groups-2000`, SHA-256
`784f2fc696cc43c5e4375b8d1414439cce180a7273caa620aa27a9c4d8d1809c`).

The proof uses `positivePower_mem` to lift the continuous power curve to
the polynomial group. The curve has preconnected image and passes
through the identity at exponent zero. Every open subgroup is also
closed, so an open subgroup containing the identity contains the
whole curve.
