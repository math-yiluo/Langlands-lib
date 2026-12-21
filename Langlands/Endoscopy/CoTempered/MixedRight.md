# The original mixed extension in the order for opposite induction

For the length-two block of AGIKMS Proposition 4.5.2, pp. 94–95, write
\(I_0\) for the product of the two half-shifts of a segment head and
\(P\) for the centered tempered factor. The mixed term in the comparison
after duality has the tempered dual first. The opposite induction formula
of Theorem B.2.3(5), p. 159, motivates the order \(I_0\times P\) before
duality. This module constructs the original sequence in that order. It
does not apply the duality formula or assume commutativity of the two
induced representations.

`InputSequence.rightProduct` applies the binary induction functor with
identity on the right factor to the injection and the quotient map.
Finite length and exactness in the first variable give the new short exact
sequence. `Original.rankCast` transports the whole sequence along an
equality of total ranks by equality elimination.

`Original.standard_right` proves that the middle is a quotient of a
precedence-ordered standard module. A segment of the first factor has
center \(1/2-i\) with \(i=0,1\), and each segment of the second has
center zero. Precedence would require a rise of at least one. The product
lemma for standard quotients therefore applies in this order.

In `Original.withRight` the ends are irreducible by Bernstein's unitary
product theorem, using the assumed unitarizability of the left submodule,
the centered Speh head for the left quotient and the centered tempered
head on the right. The standard quotient result gives scalar
endomorphisms of the middle. Thus `Original.extension` applies to obtain
nonsplitting. `Diagonal.standard_pair` and `Diagonal.rightFamily`
specialize the argument to the ordered pair and its union and intersection
from `MixedDiagonal`, whose centered heads give the required unitarizable
submodule.
