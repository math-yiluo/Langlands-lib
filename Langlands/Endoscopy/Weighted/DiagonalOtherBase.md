# The common function field of the two quotient charts

Write \(B_i\) for `P.rationalPatch i`, \(A_i\) for the subring
`P.deckFixed i` and \(t_i\) for the invariant `fixedParameter`. Fix distinct
chart indices \(s,r\). Let \(E\) be a fraction field of \(B_r\) and
let \(F\) be a field over \(A_r\) embedded compatibly in \(E\).
The embedding `otherChart` of \(B_s\) in \(E\) restricts to an embedding
`otherBase` of \(A_s\) in \(F\). If \(F\) is a fraction field of \(A_r\),
it is also a fraction field of \(A_s\) via this embedding.

This follows from the overlap and gluing formulas in `DiagonalOtherChart`
and `DiagonalSections`. For \(x\in A_s\) and every sufficiently large \(m\)
there is a \(y\in B_r\) with
\[
  y = \operatorname{otherChart}(x)\,t_r^m
\]
in \(E\). Each deck transformation takes the gluing to another gluing with
the same \(x\). Injectivity of restriction to the overlap forces it to fix
\(y\). Thus \(y/t_r^m\) belongs to the image of \(F\). Inverting the
isomorphism of \(F\) onto this image gives the homomorphism `otherBase`.
The resulting scalar tower, preservation of constants and the relation
\(t_r t_s=1\) follow by mapping into \(E\).

Finally, for a fraction of elements of \(A_r\), glue its numerator and
denominator to elements of \(A_s\) using a common exponent. In \(F\) the
resulting elements are the originals multiplied by the same nonzero
power of \(t_s\), so their quotient is the original fraction.
