# Scaled rational masses in every extension degree

`Langlands.Ngo.Counting.scaledExtensionComparison` proves
[`ScaledExtensionComparisonStatement`](ScaledExtensionComparison.md).
For the two actions and characters in the statement, write \(A_n,A'_n\)
for the [geometric masses](DegreeTwists.md) in degree \(n>0\).
[`scaledDegreeComparison`](ScaledDegreeComparisonProof.md) supplies the
finiteness of both twist groupoids needed to form these masses.

For a finite extension \(E/k\), let \(d=[E:k]\), which is positive by
`Module.finrank_pos`. Applying [`extensionMass`](ExtensionMassProof.md)
to each action gives
\[
\begin{aligned}
 \mathrm{IsExtensionMass}(k,G,a,\chi,E,m)&\iff m=A_d,\\
 \mathrm{IsExtensionMass}(k,G',a',\chi',E,m')&\iff m'=A'_d.
\end{aligned}
\]
Taking the indicated values proves existence. The forward implications
give uniqueness for each action independently of any comparison.

Now fix \(b,b',N\in\mathbb N\) and assume the scaled equality has witnesses
over every extension of degree at least \(N\). For each \(n>0\) with
\(N\le n\), take \(L=\mathtt{FiniteField.galoisExtension}\ k\ n\).
This field is finite over the finite field \(k\), and
`FiniteField.finrank_galoisExtension` gives \([L:k]=n\).
Substituting the two geometric masses for the witnesses over \(L\)
and rewriting the degree gives
\[
 b^n A_n=(b')^n A'_n.
\]
The comparison in `scaledDegreeComparison` therefore gives this equality
in every positive degree. Applying it at \(d\) and using the two forward
implications proves the identity for any rational masses over \(E\).
This includes \(E=k\) with \(d=1\). Neither scale factor is cancelled,
so either base may be zero.
