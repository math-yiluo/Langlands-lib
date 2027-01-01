# Canonical automorphic Hilbert spaces under Weil restriction

Let \(K/F\) be an extension of number fields. Let \(W/F\) and \(G/K\) be affine connected reductive groups locally of finite type and let \(w\) identify \(W\) with the Weil restriction of \(G\). Write \(e\) for the resulting adelic isomorphism `ambientEquiv F K w`.

`CanonicalWeilIsometryStatement` asserts that there exists a complex linear isometric equivalence
\[
T : L^2([W])\longrightarrow L^2([G]),\qquad
T R_W(g)y=R_G(e(g))Ty.
\]
Here both spaces use the canonical split-centre quotients and the specific `canonicalMeasure` of `AdelicRestrictionSplitCentreCanonical`. The actions are the canonical right translations on the full Hilbert spaces.

This is an internal consequence of the positive subgroup and norm-one quotient comparisons in `AdelicWeilPositiveQuotient`. The normalization allows a positive scalar between the transported and chosen Haar measures. For a general linear group over \(K\), it supplies the untwisted intertwiner used in `CriticalCoordinatesStatement`.
