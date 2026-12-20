# Proof of the generic fiber over a connected even orthogonal packet

The theorem `Langlands.Endoscopy.Tempered.outerGenericFiber` proves
[`OuterGenericFiberStatement`](OuterGenericFiberStatement.md) in all its
universes. The setting is that of the statement: a tempered residual key
\(x\) of positive degree in a proper Levi \(M\) of \(G\), with even orthogonal
kind, signs on full representatives, zero Arthur element and an injective
pairing on full occurrences. Further, \(s\) lies outside the determinant kernel
\(A^+\), \(\epsilon\) is an outer involution, the subgroup \(N\) with character
\(\psi\) maps onto \(U\) with character \(\chi\) by \(h\), and
`DetectsOuterGeneric` holds. Finally, each restricted full occurrence has a
splitting `S b` whose summands are identified with connected models
`ρ (tag b k)`, the labels agree with the full signs on `ConnectedElements`, and
`Generic.SmoothStrong U χ ρ label` holds. Call a full occurrence \(d\)
*generic* when the space `functionals N ψ (packetRep B x d)` is nontrivial.

## Smaller degree and ECR2 at \(x\)

`Classification.standardDescent` gives `M.residual.Smaller G`, so
`x.G.Smaller G` since `x.G = M.residual`. This is the first conclusion. The
lower-degree ECR2 hypothesis then gives `D.ECR2 x`.

## A generic occurrence has trivial character on \(A^+\)

Let \(d\) be generic and let \(\ell\) be a nonzero functional in
`functionals N ψ (packetRep B x d)`. By `Splitting.total` every vector \(v\)
equals \(\sum_k \iota_k(p_k v)\), where \(\iota_k\) and \(p_k\) are the
inclusion and projection of summand \(k\) of `S d`. Hence
\(\ell\circ\iota_k\neq 0\) for some \(k\), since otherwise \(\ell\) vanishes.
Choose an equivalence \(e\) of the summand with `ρ (tag d k)` and put
\(\ell'=\ell\circ\iota_k\circ e^{-1}\). This functional is
\((U,\chi)\)-equivariant. Indeed, write \(u\in U\) as \(h(n)\), which is
possible because \(h\) is surjective. Both \(e^{-1}\) and \(\iota_k\) are
intertwining, the image of \(h(n)\) in the full group is \(n\), and
\(\chi(h(n))=\psi(n)\). The functional \(\ell'\) is nonzero because \(e\) is
surjective. So `ρ (tag d k)` is generic.

`Generic.SmoothStrong` provides a connected class \(a_0\) that is the only
generic one and whose label is identically one. Thus `tag d k = a₀`. Every
\(t\in A^+\) defines an element of `ConnectedElements B x`. The label
hypothesis then gives
\[
  \langle t,\pi_d\rangle = \mathrm{label}(a_0)(t) = 1 .
\]

## Generic occurrences are determined by their sign at \(s\)

Let \(a\) and \(b\) be generic with
\(\langle s,\pi_a\rangle=\langle s,\pi_b\rangle\). Their pairings are additive
characters of the quotient \(A/(A^0+\langle z\rangle)\). To show they are
equal, write an element as the image of some \(t\in A\). If \(t\in A^+\), both
values are one. Otherwise the determinant, with values in \(\mathbb{Z}/2\), is
one at both \(t\) and \(s\), so \(t-s\in A^+\). The character property then
gives
\[
 \langle t,\pi\rangle=\langle s,\pi\rangle\,\langle t-s,\pi\rangle
 =\langle s,\pi\rangle
\]
for \(\pi=\pi_a,\pi_b\). Injectivity of the pairing gives \(a=b\).

Since every sign is \(\pm1\) (`B.Paired x`), among three generic occurrences
two share the sign at \(s\). So two of the three coincide.

## At least two generic occurrences

Unfold `DetectsOuterGeneric` into tests \(f_k\), matched tests \(h_k\) and
coefficients \(c_k\). Write
\(t_j=\sum_k c_k\,\Theta_{\pi_j}(f_k)\) for the detected scalars. The
computation is that of `outerPairing`. ECR2 at \(x\), with zero Arthur element
and even orthogonal index two, evaluates every \(h_k\) as
\(\tfrac12\sum_j\langle s,\pi_j\rangle\Theta_{\pi_j}(f_k)\). The normalization
\(\sum_k c_k\,(\text{value of }h_k)=1\) therefore becomes
\[
 \sum_j \langle s,\pi_j\rangle\, t_j = 2 .
\]
For a nongeneric \(j\) the functional space is a subsingleton, so
\(t_j=0\). For a generic \(j\), a nonzero functional \(\ell\) satisfies
\(\ell\circ\pi_j(\epsilon)=t_j\ell\) with \(\pi_j(\epsilon)^2=1\). Hence
\(t_j^2=1\), and \(\langle s,\pi_j\rangle t_j\) is a sign.

If no occurrence is generic, the sum is \(0\neq2\). If exactly one occurrence
\(a\) is generic, the sum is the sign \(\langle s,\pi_a\rangle t_a\neq 2\).
Hence there are generic occurrences \(a\neq b\). Any generic \(d\) equals
\(a\) or \(b\) by the previous section, since \(a\neq b\). This is the second
conclusion.

## The outer involution on Whittaker functionals

The third conclusion is `outerPairing` applied to \(x\), \(s\), \(\epsilon\),
\(N\) and \(\psi\). Its inputs are the kind, temperedness, signs, zero Arthur
element, \(s\notin A^+\), the involution, ECR2 at \(x\), the detecting
combination and the count just proved.
