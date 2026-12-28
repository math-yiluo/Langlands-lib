# Local central adjustment of the endoscopic element

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations*, §4.2, uses local triviality of the connecting class to obtain fixed local representatives of the endoscopic element modulo the dual center. This module implements that step in the matrix model `GlobalStandardEndoscopicDatum`.

`localAdjustment` works separately on each `localizeStandard`. In the convention of `Data.Cohomologous` a witness $z$ satisfies $c(w)=z\,w(z)^{-1}$. For an element $(g,w)$ of the localized extension, the defining relation of the datum now reads $sgs^{-1}=zgz^{-1}$. Thus the multiplier is $z^{-1}$. The adjusted element $z^{-1}s$ commutes with the full extension. `ratio_fixed` shows that two multipliers differ by a central element fixed by the local extension. No global trivialization of the class occurs.

`centerSemisimple_of_model` places each central element of a global dual model in a dual torus by the torus centralizer property and uses the weight diagonalization in that model. This semisimplicity is preserved by Weil pullback. The adjusted element is a product of commuting semisimple elements and has the same centralizer inside the dual group as $s$.

`CentralAdjustment.datum` therefore gives an ordinary local datum with the same extension, dual group and splitting, with the adjusted element and the unit commutator cocycle. This constructs the fixed ordinary element prior to lifting it to the refined plus center.
