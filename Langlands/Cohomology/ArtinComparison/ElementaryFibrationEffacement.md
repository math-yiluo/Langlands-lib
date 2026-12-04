# Effacement through the rows of a direct image

Let \(f : X \to S\) be a morphism of complex schemes locally of finite type,
\(R\) a commutative ring, \(F\) a sheaf of \(R\)-modules on \(X(\mathbf C)\),
\(D\) the ordinary direct image along \(f(\mathbf C)\), \(K\) the
direct-imaged injective resolution `ordinaryDirectImageResolution S X f R F`
(so that \(H^q(K) = R^qD(F)\)) and \(E\) base change of étale objects along
\(f\).

`effacedAtComplexPoints_pullbackSections_of_twoRows` assumes that
\(R^{i+2}D(F) = 0\) for all \(i\) and that the presheaves of derived sections
of \(H^0(K)\) in degree \(n+2\) and of \(H^1(K)\) in degree \(n+1\) on étale
objects of \(S\) are effaced at complex points. It concludes that the
presheaf \(U \mapsto H^{n+2}(E(U)(\mathbf C), F)\) on étale objects of \(S\) is
effaced at complex points. The vanishing makes \(K\) exact in degrees at
least two, `effacedAtComplexPoints_of_etaleObjectEdgeRows` gives the
effacement of the middle term, and
`ordinaryDirectImageResolutionEvaluationIso` identifies the middle term
naturally with the required presheaf.

`constantLocalEffacementAt_of_effacedBase` concerns the constant sheaf
\(M\) on \(X(\mathbf C)\). If \(U \mapsto H^{q+1}(E(U)(\mathbf C), M)\) is effaced
at complex points of \(S\), then `ConstantLocalEffacementAt X R M q x` holds
at every complex point \(x\) of \(X\). Apply the hypothesis to the identity
étale object of \(S\) and the image of \(x\). The refinement \(V \to S\) has a
point over \(f(x)\), and \(E(V) = X \times_S V\) is an étale object of \(X\)
with a point over \(x\) on which the class vanishes.

This is the step of SGA 4, Exposé XI, Lemme 4.5
(`sga4-1973-tome3-deligne-xvii-original-scan`, printed pp. 75–77,
PDF pp. 78–80) that passes from the base of an elementary fibration to its
total space.
