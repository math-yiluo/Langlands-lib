# The middle exchange on bounded Levi parameters

`otherWingLevel c` is obtained from `wingLevel c` by changing the
last sign in the cocharacter lattice of split type D. Galois acts
trivially and the extension bit is false. The two levels describe the
connected dual Levis of the two completed flags in the matrix coordinates
of AGIKMS, Appendix A.3. This gives the comparison of the two product
charts used for the representations in §2.5.

## Matching the level to the flag

Let \(s\) be `swapLast (m+1)` and let \(p\) exchange the middle two
basis vectors. The row of \(s\) at \(p(i)\) is \(i\), so the exponent
at \(i\) of the new level equals the exponent at \(p(i)\) of the original.
By `Even.Geometry.raw_exp` this is the negative of the new flag label in
`otherSpecialPair_eq` and `otherFullPair_eq`.

The original cocharacter has nonnegative decreasing coordinates by the
cut inequalities. Pairing it with differences and sums of distinct axes
proves dominance. The signed action of \(s\) preserves the positive
coroots and the dot product, so the second level is also standard. The
same invariance identifies the two sets of positive Levi coroots by
restricting to zero pairings. This gives `wingLevel_relative`, including
the extension condition since both bits are false.

## Transport of the parameter

`exchangeWingParameter` is the relative transport of
`ClassicalAdjointTransport`. Thus boundedness is equivalent before and
after transport. By `Parameter.transport_swapLast` and
`twistGroup_orthogonal`, the new value at \(g\) is
\[
       r\,\Phi(g)\,r^{-1}, \qquad r=\texttt{evenExchange}\ m.
\]
For `wingAssembly`, this is precisely the matrix of `otherSpecialEquiv`
over the complex numbers on the original list of GL values.
`realOtherWingParameter` and `complexOtherWingParameter` apply this
identity to the bounded parameters supplied by the two product parameter
relations. The complex chart is used on the dual side for both fields.

For the stable completed flag with \(c.\mathrm{last}=m\), the full
inducing Levi in AGIKMS §1.2 also contains the reflection. The comparison
here concerns the connected dual groups and their outer action. It does
not construct an extension of a representation to the disconnected Levi.
