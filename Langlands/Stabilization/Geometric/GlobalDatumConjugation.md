# Conjugation of ordinary global endoscopic data

The change of representatives for the elliptic extensions in Arthur,
*On the transfer of distributions. Weighted orbital integrals*, (9.14),
uses conjugation by the dual group. This module implements that operation
for the matrix model of Kottwitz and Shelstad, *Foundations of twisted
endoscopy*, §2.1, (2.1.1)–(2.1.6), with trivial twist and prescribed
trivial class. It uses `GlobalStandardEndoscopicDatum` from
`Langlands.Endoscopy.Data.Localization` for any family of local Weil maps.

For a dual element $x$, `conjugate` sends the subgroup $\mathcal H$ to
$(x,1)\mathcal H(x,1)^{-1}$ and $s$ to $xsx^{-1}$. The actual cocycle
$c$ in the conjugation relation (2.1.4a) takes values in the dual centre,
so $xc(w)x^{-1}=c(w)$. The conjugated datum therefore uses exactly the
same cocycle and the same local coboundary witnesses. The construction
does not require a global coboundary.

Conjugation is continuous on the product because it acts continuously on
the matrix coordinate and fixes the Weil coordinate. Pulling back by its
inverse proves closedness in the ambient subgroup. Composing with the
given section preserves splitting. A change of basis preserves
semisimplicity, and the two conjugations by $x$ and $x^{-1}$ map the
identity components of the two centralizers into each other. This gives
the required description of the dual of the new subgroup.

`equivalent_conjugate` exhibits $x$ as an equivalence with central
multiplier one. For `elliptic_conjugate`, inverse conjugation takes the
identity component of the new fixed centre into that of the old one.
By ellipticity this image lies in the ambient centre, where conjugation
by $x$ is the identity. This proves ellipticity after transport.
