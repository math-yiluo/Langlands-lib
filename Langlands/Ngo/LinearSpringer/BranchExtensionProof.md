# Descent of Laurent units up to integral units

`branchExtension` proves `BranchExtensionStatement`. It is a scalar
extension calculation for the normalized quotient of Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §3.6.2, p. 46.

Let \(k\) be algebraically closed and \(L/k\) any field extension. Let
\(B\) be a finite free commutative algebra over \(O=k[[t]]\) and assume
every maximal ideal of \(B\) is principal. Put
\[
  S=B\otimes_O L[[t]],\qquad E=B\otimes_O k((t)),\qquad
  F=B\otimes_O L((t)).
\]
Localization at \(t\) gives an \(O\)-algebra map \(k((t))\to L((t))\).
Fix any such map \(f\). It induces \(E\to F\), compatible with the
map \(S\to F\) on elements from \(B\).
Freeness of \(B\) makes both \(B\to E\) and \(S\to F\)
injective. In particular, any element of \(B\) invertible in \(E\)
acts by an injective multiplication on both \(B\) and \(S\).

In `residue` and `baseDivides`, let \((p)\) be a maximal ideal of \(B\).
Its contraction to \(O\) is maximal by integrality, so \(t\) vanishes in
\(B/(p)\). Thus the finite map \(O\to B/(p)\) factors through the constant
coefficient map to \(k\). The induced map from \(k\) is finite and
surjective since \(k\) is algebraically closed. The tensor quotient
formula now identifies \(S/pS\) with \((B/(p))\otimes_O L[[t]]\). Every
element comes from a series over \(L\) and hence from its constant
coefficient, as \(t\) vanishes. Every nonzero element is therefore
invertible. In particular if \(p\) divides a product in \(S\), it divides
one of its factors.

Suppose \(a,b\in S\) satisfy \(ab=c\) for \(c\in B\) invertible in \(E\).
Finiteness over \(O\) makes \(B\) Noetherian. Induction on the principal
ideal \((c)\) in `pullDivisor` gives \(a=d u\) for \(d\in B\) invertible
in \(E\) and \(u\in S^\times\). If \(c\) is a unit of \(B\), take \(d=1\).
Otherwise choose a maximal ideal \((p)\) containing \(c\) and write
\(c=pr\). Both \(p\) and \(r\) become invertible in \(E\), so they can be
cancelled. In particular \((r)\) strictly contains \((c)\), since equality
would make \(p\) a unit of \(B\). Divide either \(a\) or \(b\) by \(p\)
and apply induction to \(r\). If \(a\) was divided, restore \(p\) in the
factor \(d\).

Finally, `decompose` and `clearTensor` clear denominators in a Laurent unit \(x\) and its inverse
using powers \(t^n\) and \(t^m\), respectively. This is done by tensor
induction, using the Laurent localization on pure tensors and adding
the two exponents for a sum. The resulting elements \(a,b\) of \(S\)
satisfy \(ab=t^{n+m}\) by injectivity into \(F\). Applying the preceding
calculation gives the required factorization of \(x\) with source
Laurent unit \(d t^{-n}\) and target integral unit \(u\). Thus
\[
 x=(1\otimes f)(d t^{-n})\,(1\otimes\iota)(u),
\]
where \(\iota:L[[t]]\hookrightarrow L((t))\) is the inclusion.
