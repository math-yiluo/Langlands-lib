# Twisted traces on Jordan fibers

The support condition of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.5.1–2, pp. 119–122, uses the semisimple part
of a twisted point. The trace functions here are an internal construction
of invariants constant along these fibers.

For a group scheme over a field and an automorphism \(\alpha\), a
`TwistedTrace` consists of a matrix representation \(\rho\) and a matrix
\(A\) satisfying
\[
  A\rho(g)=\rho(\alpha(g))A
\]
on rational points. The matrix may be singular. Set \(M(x)=\rho(x)A\).
The intertwining equality gives
\(M(g^{-1}x\alpha(g))=\rho(g)^{-1}M(x)\rho(g)\), so `value`, the trace
of \(M\), is invariant.

If \(u\) is unipotent and centralizes the twisted point \(s\), then
\(\rho(u)-1\) commutes with \(M(s)\). Hence the difference
\(M(us)-M(s)=(\rho(u)-1)M(s)\) is nilpotent and has zero trace. This
calculation works at every base point. In characteristic zero for a
connected reductive group, existence of the rational Jordan decomposition
then gives `jordan`.

`Geometric` uses the same construction over the algebraic closure. Its
`read` evaluates on extended rational points. Twisted conjugation commutes
with extension and unipotence persists by
`isUnipotentSection_rationalExtend`. Thus the tuple `character` of all
such traces is invariant under geometric conjugacy and, in characteristic
zero for connected reductive groups, is a Jordan parameter. No separation
of distinct classes is needed for either property.
