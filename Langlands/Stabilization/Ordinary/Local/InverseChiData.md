# Inverse χ-data and the factor \(\Delta_{II}\)

`InverseChiDataStatement` gives the \(\chi\)-data calculation in Arthur,
*A stable trace formula III*, §6, Lemma 6.2, p. 78. The definitions come
from Langlands and Shelstad, *On the definition of transfer factors*,
§§2.5 and 3.3 (pp. 16 and 24 of the separately paginated text), as
implemented in `Langlands.Endoscopy.TransferFactor.Toral`.

Let \(X\) be an additive group with the indicated action of
\(\operatorname{Aut}_F(K)\), and let \(R\) be a finite Galois root set
in \(X\). The functions \(\chi_\alpha:K^\times\to\mathbf C^\times\)
are subject to the character and continuity conditions on the corresponding
root field units, the Galois and negation identities, and the quadratic
restriction on symmetric roots. Pointwise inversion preserves these conditions.

For \(R_H\) a finite set in \(X\), the factor is the product over the
chosen representatives of the Galois orbits meeting \(R\setminus R_H\),
\[
  \Delta_{II}(\chi,\gamma)=
  \prod_{\alpha}
  \chi_\alpha\left(\frac{\alpha(\gamma)-1}{a_\alpha}\right).
\]
The statement keeps \(a\) fixed and compares this product for \(\chi\)
and \(\chi^{-1}\). The new product equals the inverse of the old one.
For regular \(\gamma\), meaning \(\alpha(\gamma)\ne1\) for all \(\alpha\in R\),
the two products multiply to one. Thus the same inversion holds for ratios
between regular points.

This calculation allows arbitrary \(a_\alpha\in K^\times\) and arbitrary
homomorphisms \(\gamma:X\to K^\times\), since the same representatives occur
on both sides. The Library extends character values to zero by zero and
uses \(0^{-1}=0\) in \(\mathbf C\). Only the inverse equality is asserted
at singular points. The argument is local and needs no induction hypotheses.
The auxiliary embedding for \(\Delta_2\) on pp. 79–84 is a separate issue.
