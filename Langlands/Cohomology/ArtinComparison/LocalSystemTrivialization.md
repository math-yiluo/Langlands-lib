# Étale trivializations of finite locally constant classical sheaves

## Statement

`hasAffineEtaleLocalTrivializations_of_isFiniteLocallyConstant` assumes
`AffineRiemannExistenceStatement` (module
`Langlands.Cohomology.ArtinComparison.ConstantEffacementDegreeOne`). That
statement says: for every smooth affine scheme \(X\) over \(\mathbf C\), every
surjective covering map \(\pi : T \to X(\mathbf C)\) with finite fibres is
isomorphic over \(X(\mathbf C)\) to the complex points \(U(\mathbf C)\) of an
étale \(X\)-scheme \(U\) with finite structure map, mapped to
\(X(\mathbf C)\) by `classicalSiteMap`.

Under this assumption, let \(S\) be a smooth scheme over \(\mathbf C\), \(R\)
a commutative ring and \(G\) a sheaf of \(R\)-modules on the complex points
\(S(\mathbf C)\) with the classical topology. Suppose \(G\) satisfies
`TopCat.Sheaf.IsFiniteLocallyConstant` (module
`Langlands.Topology.FiniteLocallyConstantSheaf`): locally it is the constant
sheaf of a module with finite underlying set. Then \(G\) satisfies
`HasAffineEtaleLocalTrivializations` (module
`Langlands.Cohomology.ArtinComparison.ConstantEffacement`). That is, for every
complex point \(x\) of \(S\), every étale \(S\)-scheme \(U\) and every point
\(z\) of \(U\) over \(x\), there are an étale \(S\)-scheme \(W\) with affine
source, an \(S\)-morphism \(g : W \to U\), a point \(w\) of \(W\) over \(x\)
with \(g(w) = z\), and an \(R\)-module \(M\) with finite underlying set. The
restriction of \(G\) to the complex points of \(W\)
(`restrictToEtaleObject`) is isomorphic to the constant sheaf with value
\(M\).

This is the part of Théorème 4.4(i) of SGA 4, Tome 3, Exposé XI (printed
p. 74, PDF p. 77) used in the proof of Lemme 4.5 (printed p. 76, PDF p. 79):
there, locally constant sheaves with finite fibres on \(X_{cl}\) are treated
as étale sheaves, which become constant étale locally. The proof of 4.4(i)
(printed p. 75, PDF p. 78) deduces it from the equivalence of finite coverings
in Théorème 4.3 (printed p. 73, PDF p. 76).

## Proof

Write \(y\) for the image of the closed point under \(z\) in \(U\). The scheme
\(U\) is smooth over \(\mathbf C\), so its stalks are domains
(`Langlands.AlgebraicGeometry.smoothNormalDomainStalks`). Hence \(y\) has an
irreducible open neighbourhood
(`Langlands.AlgebraicGeometry.HenselianBirationalSolution.exists_isIrreducible_open_nhds`)
and inside it an affine open neighbourhood \(O\), again irreducible. Let
\(Y\) be \(O\) as a scheme over \(\mathbf C\) (`openOver`). It is smooth,
affine and connected. Its complex points are connected
(`connectedSpace_complexPoints_of_smooth`) and locally connected
(`locallyConnectedSpace_complexPoints_of_smooth`). Let
\(p : Y(\mathbf C) \to S(\mathbf C)\) be the map induced by
\(O \to U \to S\).

The inverse image \(p^{*}G\) is finite locally constant
(`TopCat.Sheaf.IsFiniteLocallyConstant.pullback`).
`TopCat.Sheaf.exists_trivializing_finiteCovering` gives a module \(M\) with
finite underlying set and a surjective covering map
\(\pi : E \to Y(\mathbf C)\) with finite fibres. Along \(\pi \circ q\), for
every continuous \(q\) into \(E\), the inverse image of \(p^{*}G\) is constant
with value \(M\). Riemann existence identifies \(\pi\) with the complex points
of a finite étale \(Y\)-scheme \(V\), whose source is affine because \(V \to Y\)
is an affine morphism. Take \(W = V\) as an étale \(S\)-scheme through
\(V \to O \to U \to S\), and let \(g\) be \(V \to O \to U\).

The point \(z\) factors through \(O\) (`openPointLift`), giving a complex
point of \(Y\). By surjectivity of \(\pi\) and the identification above, it
lifts to a complex point of \(V\), which is the required \(w\).

The restriction of \(G\) to the complex points of \(W\) is the ordinary
inverse image along their map to \(S(\mathbf C)\)
(`TopCat.LocalHomeomorphOver.restrictionIsoOrdinary`). This map factors as the
identification of the complex points of \(W\) with those of \(V\), followed by
\(V(\mathbf C) \cong E\), \(\pi\) and \(p\). Inverse images compose
(`Langlands.DeligneFormalSpace.inverseImageCompIso`), so the restriction is
isomorphic to the inverse image of \(p^{*}G\) along a map of the form
\(\pi \circ q\), which is constant with value \(M\).
