# Finiteness of elliptic extensions in a twisted Levi family

`Langlands.Endoscopy.MW.EllipticFinitenessStatement` expresses the
finiteness assertion of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.3 (3), pp. 61–62, using
`Data.EndoscopicDatum` and the common coordinates of `DualProduct`.

Let \(M\) be a twisted L-subgroup with reductive matrix model, and fix
a datum \(D\) for that subgroup. Write \(K\) for the center of its dual
fixed by both the Weil action and the twist. In the matrix coordinates
these conditions mean commuting with the first components of the
subgroup and with the twisting matrix. The denominator is
\(K\cap Z(\widehat G)\). Each of its elements commutes with all first
components of the ambient L-group as well. Thus it consists precisely
of the jointly fixed ambient central elements that belong to \(K\).

Fix a central translate \(z\in Z(\widehat M)\) and put
\(\widetilde\zeta=zD.s\). Consider the classes of \(x\in K\) modulo
the denominator for which there is an elliptic ambient datum \(E\)
with parameter \(x\widetilde\zeta\) and subgroup
\[
  C_{\widehat G}(x\widetilde\zeta)^\circ\,D.\mathrm{group}.
\]
This set of classes is finite. Ellipticity is the connected fixed-center
condition of `Data.EndoscopicDatum.IsElliptic`. No ellipticity condition
on \(D\) is needed for finiteness. Nonemptiness is a separate question.
