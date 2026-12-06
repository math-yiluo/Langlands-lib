# The norm-one adelic realization of the Harris quotient

The rational orbital sum in Kottwitz's Lemma 4.1 uses the quotient of
the adelic similitude group by the connected real split centre. In the
Harris CM setting this centre consists of the positive real scalars.
The source is Robert E. Kottwitz, *On the \(\lambda\)-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
printed p. 660.

`normOneAdelicEquiv` identifies `cmHarrisAdelicNormOne` with
`KottwitzGlobal.QuotientPoints`. It applies the inverse of the real
similitude chart and then divides the real point by the positive square
root of the absolute real multiplier. The finite coordinate is unchanged.
An element of the kernel has finite coordinate one, so the adelic
norm-one condition forces its real multiplier to have absolute value
one. Its normalized real coordinate then equals the original real
coordinate, which proves injectivity. The inverse applies the real chart
and multiplies the real coordinate by the inverse square root of the
adelic multiplier norm. This scalar enforces the norm-one condition and
disappears on normalization. Both maps are continuous.

`normOneAdelicEquiv_diagonal` identifies the two rational diagonal maps.
The resulting subgroup equality transfers discreteness of the rational
lattice and, when the algebra is a division algebra, compactness of the
rational left quotient. `rationalPoint_injective` uses the finite
coordinate of the rational point, whose injectivity follows from
base change to the nontrivial \(\mathbb Q\)-algebra of finite adeles.
