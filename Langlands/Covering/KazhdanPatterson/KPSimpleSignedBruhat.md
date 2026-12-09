# The signed simple Bruhat identity in the cover

Let \(F\) be a field and let the coefficients of a central extension of
\(\mathrm{GL}_r(F)\) be killed by \(n\), with \(n\) nonzero in \(F\). Write
\(X(t)\) and \(Y(t)\) for the canonical root lifts in positions \((i,j)\)
and \((j,i)\), \(W(a)\) for the signed Weyl word, and \(L(a)=W(a)W(-1)\)
for the canonical coroot. For \(a\in F^\times\),
`KPLocalSimpleSignedBruhatStatement` asserts
\[
W(-1)X(a) = X(-a^{-1}) L(a^{-1}) Y(a^{-1}).
\]
This expresses the signed simple intertwining coordinate in a form whose right
root parameter approaches zero as the original coordinate tends to infinity
over a local field.

`kpLocalSimpleSignedBruhat` uses `kpLocalWeylRootLift_inv_mul` at one and at
\(a\) to write \(W(-1)W(a)=L(a^{-1})\). Expanding \(W(a)\) and cancelling its
last two root factors gives \(L(a^{-1})X(-a)Y(a^{-1})\).
The diagonal projection of \(L(a^{-1})\) rescales \(-a\) to \(-a^{-1}\)
in the \((i,j)\) root. This conjugation holds on the lifted root factors
because any two lifts of the divided parameter have the same \(n\)-th power.
