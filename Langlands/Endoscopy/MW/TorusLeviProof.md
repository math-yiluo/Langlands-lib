# Construction of the Levi space of a split torus

`Langlands.Endoscopy.MW.torusLevi` proves [`TorusLeviStatement`](TorusLevi.md)
by the argument of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.1 (9), pp. 55–56.

Choose a cocharacter \(\nu\) of the split torus for which
\(\chi=i\nu\) has centralizer \(Z_G(i)\). This is
`IsSplitTorus.exists_cocharacter_centralizer` from
[GenericTorusCocharacter](../../GroupScheme/Rational/GenericTorusCocharacter.md).
For any cocharacter, `ParabolicPair.exists_of_cocharacter` uses the
[affine dynamic decomposition](../../GroupScheme/Rational/DynamicSemistandardIntersectionModels.md)
to represent the parabolic, centralizer and unipotent subgroup. Dynamic
parabolicity ([ParabolicDynamicProof](../../GroupScheme/Absolute/ParabolicDynamicProof.md)),
reductivity of the centralizer
([CentralizerReductiveProof](../../GroupScheme/Dynamic/CentralizerReductiveProof.md))
and identification of the geometric unipotent radical
([GeometricUnipotentRadicalProof](../../GroupScheme/Dynamic/GeometricUnipotentRadicalProof.md),
[AffineGeometricUnipotentRadical](../../GroupScheme/Rational/AffineGeometricUnipotentRadical.md))
make this a parabolic and rational Levi pair.

`ParabolicPair.normalizes_of_fixed` works over any test scheme. If
\(z\theta(\chi(t))z^{-1}=\chi(t)\), then conjugating a
\(\theta\chi\)-orbit by \(z\) gives the corresponding \(\chi\)-orbit of
the conjugated point. Conjugating the extension over the affine line
works in both directions. Constancy of the orbit is also preserved and
reflected. Combining these facts with functoriality under \(\theta\)
gives both twisted normalizer conditions. Any point fixing \(i\) fixes
\(\chi\), so the geometric point in the hypothesis gives a rational
origin for the pair by `ParabolicPair.geometric_origin` of
[ParabolicDescentProof](ParabolicDescentProof.md).

For the converse, `LeviSpace.twistedCentralizer_eq` compares any point
of the joint twisted normalizer with the geometric point \(z\) fixing
\(i\). Pull a test scheme back to the algebraic closure. In the coordinates
given by the rational origin the two points lie in one orbit under left
multiplication by \(M\), so their ratio belongs to \(M=Z_G(i)\). Thus their
twisted conjugation actions agree on \(i\). This equality descends by
cancellation of the epimorphism from the pullback, and holds on every
further test scheme as required.
