# Restricting the upper series to the standard exponents

The construction follows Steps 1 and 2 of AGIKMS, Theorem 6.5.1
(pp. 114–118). It separates the six operators of the upper rectangle,
which vary over the full parameter space, from the images of the two
long operators, which are used on the line of standard exponents.

Write $p(s)$ for the affine parameter `exponents b e s`. The GL
coordinates are $s+(b-1)/2-i$ for $0\leq i<b$ and the residual
coordinates are the fixed $e_j$. The restricted series `onLine` keeps
the parabolic, inducing representation before twisting and compact
subgroup, and evaluates the twisting family at $p(s)$.

The full charts are based at the origin of parameter space. The line
charts are based at $p(0)$. In `Series.regular_onLine`, transport the
input from $p(0)$ to the origin and precompose the testing functional
with transport from the origin back to $p(0)$. Two successive chart
changes equal the direct change since restriction to the compact subgroup
is injective. Thus the line coefficient near zero is $a(p(s))/d(p(s))$,
where $a$ is the given entire numerator and $d(p(0))\ne 0$. Analyticity
follows by composition and division. The proof imposes no value of the
operator on the zero set of $d$.

`Mixed.UpperSeries` contains the six families, with the sorted target
given by Weyl translation. `Images` gives factorizations of the long
operators through the maximal induction and its Weyl translate. Its
`diagram` uses the quotients and inclusions in those factorizations.
Their defining equations recover the original rectangle at **every**
point on the line. `Images.regular` applies the coefficient argument to
five families, uses the two factorizations, and combines the results with
the separate regularity hypothesis for the maximal operator.

`Images.upper` constructs `UpperLine` using `MixedLineStatement` for the
continuation along the auxiliary lines. It assumes the multiplicative
system at imaginary parameters and a cleared numerator for the dotted
operator with the additional factors from the moving roots. The latter
may vanish at $p(0)$. The construction needs continuation only on the
punctured line and makes no regularity claim for the dotted operator
at zero on the full induction.
