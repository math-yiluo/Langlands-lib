# The star sign under isomorphisms of fields

`KPStarSignRingEquivStatement` states that a ring isomorphism between nonarchimedean
local fields of characteristic different from two preserves `kpStarSign` under entrywise
transport of matrices in $\mathrm{GL}_r$. It applies to the whole function defined in
`MetaplecticStarMap`, including the default values when entries of symbols vanish.

This is an algebraic consequence of the definition. `kpStarSign_ringEquiv` uses the
monicity of the characteristic polynomial to identify the two multisets of normalized
factors, with multiplicities. For an irreducible factor $P$, `AdjoinRoot.mapRingEquiv`
identifies the root fields, carrying the distinguished root $x$ and the element
$(-1)^r\chi(-x)/(2x)$ to the corresponding entries for the transported polynomial
$\chi$. The test for vanishing therefore agrees. For nonzero entries,
`kpQuadraticSymbol_ringEquiv` transports the quadratic norm equation in both
directions, as in the symbol argument of `KPStarSignScaleRoots`.

Finally, the matrix of the operator on skew-symmetric matrices commutes with entrywise
transport. Its determinant, the root-sum discriminant, thus gives the same final
quadratic symbol or the same default value. Multiplying gives the claimed equality.
