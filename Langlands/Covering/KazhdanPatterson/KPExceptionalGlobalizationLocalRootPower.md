# Root powers over the diagonal of a torus-pairing cover

This module works in a central extension of a group \(G\) by a
commutative group \(A\), given by a central two-cocycle \(\sigma\), with
a homomorphism \(d\colon U^r\to G\) from tuples of a commutative group
\(U\). Its hypothesis is that \(\sigma\) restricted to the image of
\(d\) is the torus pairing of a bimultiplicative symbol
\(H\colon U\times U\to A\) with twisting integer \(c\):
\(\sigma(d(t),d(s))=\) `torusPairing H c t s`.

`kpDiagonalCover_pow` computes powers of an element \(x\) over
\(d(t)\). By induction on \(k\), using
\(\binom{k+1}{2}=\binom{k}{2}+k\),
\[
x^k=\iota\bigl(x_A^{\,k}\,\langle t,t\rangle^{\binom{k}{2}}\bigr)\,
s\bigl(d(t^k)\bigr),
\]
where \(x_A\) is the coefficient of \(x\), \(\iota\) the inclusion of
\(A\), \(s\) the distinguished section and \(\langle\,,\rangle\) the
torus pairing. `kpDiagonalCover_commutatorElement` shows that the
commutator of elements over \(d(t)\) and \(d(s)\) is the inclusion of
`torusCommutatorPairing H c t s`, the quotient
\(\langle t,s\rangle/\langle s,t\rangle\).

`kpDiagonalCover_rootPower` combines the two. If every element of
\(A\) is killed by \(n\), the coefficient \(x_A^{\,n}\) disappears and
\[
x^n\,[x,y]^{\binom{n}{2}}
=\iota\bigl((\langle t,t\rangle\,
[t,s])^{\binom{n}{2}}\bigr)\,s\bigl(d(t^n)\bigr)
\]
for \(y\) over \(d(s)\), where \([t,s]\) is the commutator pairing.

For a field \(F\), \(U=F^\times\) and a skew-symmetric symbol \(H\),
`torusCommutatorPairing_kpRootDiagonal_sign` evaluates the commutator
pairing of the root diagonal \(\alpha^\vee(a)\) of a pair \(i\ne j\)
(entry \(a\) at \(i\), \(a^{-1}\) at \(j\), `kpRootDiagonal`) with the
sign tuple \(-1\) at \(i\) and \(1\) elsewhere: it is \(H(a,-1)^{-1}\).
The determinant of \(\alpha^\vee(a)\) is \(1\), so the \(c\)-part of
the pairing vanishes. The Library's `torusPairing_kpRootDiagonal`
gives \(\langle\alpha^\vee(a),\alpha^\vee(a)\rangle=H(a,a)^{-1}\).

`kpDiagonalCover_rootPower_kpRootDiagonal` is the resulting local
root-power identity. Suppose also that \(H(a,-a)=1\) for every \(a\), as
for Hilbert symbols. Let \(x\) lie over \(d(\alpha^\vee(a))\) and \(y\)
over the sign tuple at \(i\). Then
\[
x^n\,[x,y]^{\binom{n}{2}}=s\bigl(d(\alpha^\vee(a)^n)\bigr),
\]
because the correction is
\(\bigl(H(a,a)^{-1}H(a,-1)^{-1}\bigr)^{\binom n2}
=H(a,-a)^{-\binom n2}=1\).

The element \(x^n[x,y]^{\binom n2}\) has the shape of the Library's
`kpRootPowerLift`, whose values enter the root and exceptional
characters of Kazhdan and Patterson. The identity above shows that in a
cover whose diagonal cocycle is the torus pairing, this element is the
section of the \(n\)-th power of the root diagonal and does not depend
on the choice of \(x\) and \(y\).

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770):
§0.1, pp. 39 and 41, for the diagonal cocycle; §I.1, p. 59, and §I.2,
p. 62, where the root characters are evaluated on the distinguished
section at the powered coroot, and p. 71 for the exceptional condition.
The expression in arbitrary lifts is the Library's formulation
(`kpRootPowerLift`); its identification with the section at the powered
root diagonal is derived here.
