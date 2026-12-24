# Existence of an elliptic extension

`Langlands.Endoscopy.MW.EllipticExtensionStatement` gives the existence
assertion of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.3 (3), pp. 61–62, in the matrix coordinates
of `DualProduct`.

Let \(M\) be a twisted L-subgroup in those coordinates. Write \(K\) for
its dual center fixed by the Weil action and the twist. The condition
`DualSubgroup.IsJointLevi` means
\[
 \widehat M=C_{\widehat G}(K^\circ).
\]
This is the dual centralizer description of a twisted Levi. The statement
uses this condition directly. It assumes an algebraic ambient dual group,
a reductive matrix model for the Levi, a positive power of the twisting
matrix in \(\widehat M\), and a continuous ambient central cocycle \(a\).

Suppose the datum \(D\) for the subgroup with cocycle class represented by
\(a\) is elliptic. There is a central normalization \(z\in Z(\widehat M)\)
such that, for every Weil-fixed central translate \(w\), some \(v\in K\)
gives an elliptic ambient datum with parameter \(vwzD.s\), cocycle exactly
\(a\) and subgroup the product of the connected dual centralizer with
\(D.\mathrm{group}\). In particular \(w=1\) gives a member of
`DualSubgroup.ellipticClasses` for this normalization. Allowing \(w\)
records the freedom to change the normalized starting parameter.
