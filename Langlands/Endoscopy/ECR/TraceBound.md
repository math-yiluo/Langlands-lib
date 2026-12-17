# Bounding a twisted trace by ordinary constituents

`TwistedExtension.TraceBound` relates an ordinary finite-length Grothendieck
class to a twisted distribution. A witness consists of a finite sum of pairs.
Each pair has an admissible irreducible class in the first coordinate. The
second coordinate is either zero or the twisted trace of an involutive
extension of that representation. The relation allows a zero term for any
ordinary constituent, so it need not realize the pairs by a single extension.

This is a derived tool for the passage from ordinary multiplicities to
twisted coefficients in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, Appendix C.2–C.4. `TraceBound.actual` proves the bound
for the class and trace of any finite-length admissible extension. Induct
on a stable series and add the ordinary classes using exactness. Each fixed
step contributes its induced twisted trace. An exchanged pair contributes
zero to the trace by `Series.twisted`, while `silent_class` retains the
entire ordinary class through an expansion into admissible simple terms.

`zero_of_length` proves vanishing when ordinary length is zero. More
generally `scalar` assumes that the multiplicity of one simple representation
$Y$ equals the full length. Then, for any chosen involutive extension of
$Y$, the twisted distribution equals its twisted character times an integer
whose absolute value is at most that length. Indeed `specific_le` shows
that the length minus this multiplicity is nonnegative for every subsum.
Equality for the sum forces equality termwise. Every contributing extension
therefore lies over a representation equivalent to $Y$ and gives one of the
two signs by `TwistedExtension.signed`. Add the integer coefficients and
apply the triangle inequality.
