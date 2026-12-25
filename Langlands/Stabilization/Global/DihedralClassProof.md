# Comparing the dihedral trace sums

`dihedralClass` proves `DihedralClassStatement`. Assume
`SL2CoefficientStatement` and the data of the statement, and write \(x, y\)
for the values of \(I\) and \(A\) at the class \(c\), \(a, b\) for the values
of the transferred function of the datum \(e\) at `P.first` and `P.second`,
and \(U, D, M\) for `R.unsigned`, `R.signed` and `R.discrete`.

## The coefficient

`SL2CoefficientStatement`, applied to the quadratic field `P.E` and to the
global datum and coordinates carried by the pair `P`, gives
`arthurCoefficient P.datum = 1 / 4`. The field `P.coefficient` turns this
into `B.iota e = 1 / 4`.

## The class side

The auxiliary lemma `fiberSum` computes the value at \(c\) of a pushforward
`Finsupp.mapDomain p u` as the sum of `u` over a finite set \(s\) lying in
the fibre of \(c\) and containing every point of the support of `u` in that
fibre. It expands `Finsupp.mapDomain`, filters the support and extends the
sum by zero.

`twoClasses` evaluates the class identity `B.ClassIdentity id (I - A) T`
at the level `f`, the matching tests `g` and the class \(c\); with the
identity quotient the left side is \(x - y\). The right side is a sum over
the active data, and `P.Only` asserts that \(e\) is active. Every other
active datum contributes zero: by `P.Only` no class in the support of its
transferred function is related to \(c\), so `fiberSum` applies with the
empty set. For \(e\), the classes of the support related to \(c\) are among
`P.first` and `P.second` (again by `P.Only`), both are related to \(c\)
(`P.image` and `P.image_inv`), and they are distinct (`P.distinct`).
`fiberSum` with the set `{P.first, P.second}` therefore gives \(a + b\),
and the coefficient `B.iota e = 1 / 4` gives \(x - y = (a + b)/4\).

## The packet side

For a choice \(l\) of local labels, the product of the signs squares to one
because each sign does (`R.square`). `signWeight` checks its two possible
values \(\pm 1\) and so expresses the multiplicity `R.multiplicity l` as
\((1 + \prod_v \mathrm{sign}_v(l_v))/2\). `packetSum` expands the products
of sums \(U\) and \(D\) as sums over all choices of local labels
(`Fintype.prod_sum`). After substituting `signWeight` and separating the
signs from the traces (`Finset.prod_mul_distrib`), each term of \(M\) is the
average of the corresponding terms of the two expansions, so
\(M = (U + D)/2\).

## The error formula

The identity
\(x - M = (y - U/2) + ((a - D) + (b - D))/4\)
is a linear combination of \(x - y = (a + b)/4\) and \(M = (U + D)/2\).
Under the hypothesis \(a + b = 2D\), each direction of the equivalence
\(x = M \iff y = U/2\) is a linear combination of the assumed equation,
these two identities and that hypothesis.
