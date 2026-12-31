# Rational component stabilizers under changes of lift

Arthur's *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`), (2.4), pp. 27–28, uses the order of the
rational component stabilizer of a local unipotent class. Its invariance
under changes of lift is derived here for use before the central projection
in (2.6), p. 30. After regrouping, *A stable trace formula II. Global
descent* (`arthur-stable-trace-formula-II`), (1.4), pp. 12–13, and (2.8),
p. 25, divide by the full rational component order in the quotient.

`RationalPair.Translated.stabilizer_card` proves equality of these orders
when the semisimple lift changes by a rational central factor and rational
conjugation, and the unipotent element changes by the same conjugation
followed by conjugation in the connected centralizer at $S$. The central
factor may be any rational point of the kernel. In particular,
`SameRationalClass.stabilizer_card` gives equality for representatives of
the same simultaneous class.

Conjugation carries a stabilizing rational centralizer element to one on
the other side. To see that it stabilizes the new unipotent class, transport
the old connected correction and insert the new correction and its inverse,
conjugating the inverse by the transported rational element. Equality of
the components of two transported elements means their quotient belongs
to the neutral component. Transporting the quotient back gives equality of
the original components. Thus choosing one representative per stabilizing
component gives an injection. The reverse translation gives the opposite
cardinal inequality between these finite stabilizers.
