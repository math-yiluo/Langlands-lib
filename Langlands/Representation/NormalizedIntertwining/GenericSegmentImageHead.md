# Centered and translated segment heads

The proof of Mœglin–Waldspurger §I.11 uses translates of the centered segments
from §I.8. For a block \(\delta\) and a segment of length \(k+1\), the centered
exponents are \(k/2-j\) for \(0\le j\le k\). Translation by \(x\) replaces
each exponent by \(x+k/2-j\).

`induced_ofReal` identifies complex-parameter induction at real arguments
with the real determinant-power block product. `twistedProductTranslationEquiv`
uses the determinant twist equivalence for normalized induction and
multiplication of determinant characters on each block.
`isIrreducibleHead_translate` transports the head relation by the same
character and the resulting equivalence of induced representations.

`exists_centeredSegmentHead` takes the Langlands quotient image assertion
of §I.2 (1) as a hypothesis. The centered exponents are decreasing, so a
regular presentation at that point supplies a value whose smooth range
is the irreducible head of the centered product.

Source. C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l'École Normale Supérieure 22 (1989), 605–674,
§I.2 (1), §I.8, and §I.11.
