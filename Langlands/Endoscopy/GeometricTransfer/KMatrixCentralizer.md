# Connectedness of a torus centralizer in the endoscopic dual

This is a matrix lemma for the dual torus comparison in Mœglin–Waldspurger, vol. 1, I.1.5 and I.2.2–3. The endoscopic dual is defined using the identity component of the twisted centralizer. The connectedness needed here concerns the full centralizer of a torus **inside** that component.

`matrix_centralizer_connected` applies to a connected Zariski closed subgroup of the complex general linear group and a matrix torus in it. Here a matrix torus is a group parametrized after conjugation by diagonal monomials. Use `MatrixChart.lift` to obtain a split torus in the closure group scheme. Its scheme centralizer has a smooth closed representative, connected by the connectedness theorem for centralizers of tori. The comparison of commutation on complex points in `MatrixChart.conjugation` and `MatrixCentralizer.image` identifies its matrix image with the entire matrix centralizer. The image is connected in the classical topology by `isConnected_range_rationalMatrix`.

If the ambient dual is algebraic, the subgroup commuting with the twisted element is algebraic by the polynomial commutation equations. The theorem `StandardModel.Algebraic.neutral` gives algebraicity of its classical identity component, hence of the endoscopic dual.

`MatrixTorus.AlgebraicRealization` requires algebraicity of the ambient dual and a matrix torus as the image of the fixed cocharacters. For an MW real matrix chart the ambient condition follows from the closed representation. When the fixed torus lies in the endoscopic dual, `AlgebraicRealization.centralizer` therefore gives connectedness of its centralizer there. No reductivity hypothesis on this centralizer is used.
