# Character reductions on determinant slices of parahoric orders

`parahoricOrderSliceTraceVanishing` is the index-normalized form of
Waldspurger V.8. The distribution transforms under pullback by
conjugation through a determinant character \(\varepsilon\) that is
trivial on the units of the valuation ring. If \(\varepsilon(\varpi)\)
has order \(r\) and a block
size is indivisible by \(r\), some partial block sum is indivisible by
\(r\). The corresponding power of \(\varepsilon(\varpi)\) is nontrivial
by primitivity. Writing the determinant valuation as a power of the
uniformizer valuation gives the unnormalized test in
`lieParahoricRotationVanishing`. Linearity then gives zero on the
index-normalized test.

`parahoricOrderSliceTest_mem_biInvariant_column` treats the divisible
case used in V.6 and V.12. The uniform column parahoric of block size
\(r\) lies in the parahoric of the slice when all its block sizes are
multiples of \(r\). Left and right invariance therefore restrict to
the column parahoric.

For an admissible representation and its admissible twist by a locally
constant unramified determinant character \(\chi\),
`distribution_twist_parahoricOrderSliceTest` multiplies the ordinary
trace on the slice of determinant valuation \(v(a)\) by \(\chi(a)\).
The quotient of a determinant in the slice by \(a\) has valuation one
in multiplicative notation. Thus the character weighting is constant
on the support, and the weighted test is the corresponding scalar
multiple of the slice test.

[Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires*, V.6, V.8 and V.12](https://doi.org/10.4153/CJM-1991-049-5)
