# Localizing a rational unipotent representative

`RationalOrbit.unipotentLift` connects the rational representatives in the invariant expansion of Arthur, *A stable trace formula I*, §2, pp. 27–30, to the unipotent orbital labels in *A stable trace formula II*, §1, pp. 12–13, (1.4). It uses an already unipotent rational point, a hyperspecial level outside $S$, the hypothesis `RationalUnipotentOrbitStatement`, and a quotient measure with a specified nonzero ratio to the basis vector.

`unipotentAt` applies the rational orbit hypothesis with the central element $1$. Its semisimple equality gives $s=1$. The formula `semisimple_orbital` then puts the label over the identity on the particular tuple of components given by the rational point. The same hypothesis gives unipotence at each place. Its final equivalence supplies a conjugator in the height domain for every local unipotent point in the orbit. Forgetting the height constraint and reversing the conjugacy gives `detectsConjugacy`.

The lift retains the input quotient measure and ratio. The argument assumes the rational orbit hypothesis and does not establish existence of such a measure.
