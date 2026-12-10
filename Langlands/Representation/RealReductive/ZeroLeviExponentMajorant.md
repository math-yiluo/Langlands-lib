# A common negative majorant on the complementary split chamber

Langlands, *On the classification of irreducible representations of real algebraic
groups*, §4, Lemma 4.10, uses a single exponent bound in (4.14) for the terms
neutral on the selected face. `ZeroLeviExponentMajorantStatement` gives the
linear majorant used in that estimate. It assumes that the real parts of the
leading exponents at the selected point \(H_0\) are nonpositive and that the
neutral leading exponents are strictly negative on feasible directions that
are positive on a root vanishing at \(H_0\).

On the complementary split component, every nonzero vector in the closed
positive chamber is positive on such a root. The unit sphere in this chamber is
compact, so each neutral leading exponent has a strictly negative maximum
there. Finiteness of the leading exponents gives a single \(\delta>0\) bounding
all of these real parts above by \(-\delta\|T\|\) on the chamber. A sufficiently
small negative multiple of the sum of the complementary positive roots gives
the desired linear form.

Each active exponent is a leading exponent minus a sum of positive roots.
Neutrality at \(H_0\) implies both that its leading exponent is neutral there
and that each root in the subtracted sum vanishes at \(H_0\). The sum thus has
nonnegative value throughout the complementary chamber, so the same linear
majorant applies to the active exponent.
