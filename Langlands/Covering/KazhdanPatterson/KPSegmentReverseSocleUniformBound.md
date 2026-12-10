# The uniform Jacquet bound for the socle of a reverse segment product

For intervals of lengths \(a\) and \(b\) on a common cuspidal line in
precedence order, write \(j\) for the number of common members. The uniform
Jacquet module of the irreducible socle of the reverse product has length
at least \(\binom{a+b}{a}-\binom{a+b}{j}\).
`KPReverseSegmentSocleUniformBoundAt` states this bound at a fixed total
length, and `KPProductCalculus.reverseSegmentSocleUniformBoundAt` proves it
by strong induction.

The later peel removes its first member. The shorter reverse pair remains
linked when the original overlap is positive, and is separated when it is
zero. If the later segment is a singleton, the original pair already gives
the desired embedding. The earlier peel contributes when the two starts
differ by at least two. In that case the earlier singleton commutes with the
later segment, and the shortened pair is still in precedence order.

The two peel embeddings use a common two-block shape, with the singleton
in the first block. The fine Jacquet length on the singleton is one.
Distinct scalar power values on the first factors let the two quotient
lengths be added. If there is only one contribution, the other Pascal term
is zero. Pascal's recurrence then gives the claimed lower bound.

This is the numerical form of the Jacquet inequality in Lapid–Mínguez,
Appendix A, Lemma A.9, equations (A.3)–(A.5). The tensor Jacquet length
formula and commutation for separated pairs are inputs to the covered
argument.
