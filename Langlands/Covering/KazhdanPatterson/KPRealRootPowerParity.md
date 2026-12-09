# The real root power character in a double cover

The root power character of Kazhdan and Patterson (§II.1, p. 110) is obtained by
evaluating the power-center character on the element \(m^n[m,b]^{n(n-1)/2}\).
Here \(m\) lifts the coroot at an idele, and \(b\) lifts the diagonal matrix
with \(-1\) at the first index of the root. This module derives the even
parity of that character at every real place in degree two.

For the idele with component \(-1\) at one place and \(1\) elsewhere, take \(m\)
to be \([z,b]\), where \(z\) lifts the permutation swapping the root indices
at the chosen place. Evaluation at the chosen place gives the quotient of
the two coordinate signs. At every other place the permutation is the
identity. This identifies the projection of \(m\) with the required coroot.

The square \(b^2\) is in the central kernel because the coordinate sign has
square one. Thus \((mb)^2=(zbz^{-1})^2=b^2\). The commutator \([m,b]\) is
central and has square one, since the projections of \(m\) and \(b\) are
diagonal. The central commutator power formula gives
\((mb)^2[m,b]=m^2b^2\). Canceling \(b^2\) gives \(m^2=[m,b]\), hence
\(m^2[m,b]=1\). This proves `kpRootPowerElement_placeSign_eq_one`.
At an infinite place, evaluating the character on this identity gives
`kpRealRootPowerParity`.

The root power character is defined in [Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
