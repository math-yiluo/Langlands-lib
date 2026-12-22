# The eigenbasis conjugates the pinned torus to the elliptic torus

`UpperRootCoordinates.toPresentation` constructs `UpperRootPresentation`
from a rational pinning of the simply connected cover, a simple root
and the three matrix formulas of `UpperRootCoordinates`. The base field
\(F\) has characteristic zero, \(K\) is a separable closure, \(d\) is a
nonsquare, and \(\tau:F(\sqrt d)\to K\) selects an eigenvalue. This
specializes the torus conjugation in Langlands–Shelstad, *On the
definition of transfer factors*, §2.3, to the multiplication embedding
of the quadratic norm-one torus. The pinning and root maps are inputs.

First, `torusIso_of_containment` turns containment of two maximal tori
on points over an algebraically closed field into an isomorphism over
the ambient group. Smoothness of the source torus implies reducedness.
`SubgroupFunctor.exists_factor_of_algClosed_points` gives a morphism of
group schemes through the closed target. Maximality of the source makes
that morphism an isomorphism. `exists_conjugatingIso_of_points` applies
this argument to the conjugate of the pinned torus and the base change
of a maximal torus, using `maximalTorusBaseChange`. The calculation
`basePoints_target` identifies the resulting scheme equality with the
pointwise relation `IsConjugatingIso`.

For \(\mathrm{SL}_2\), `isIso_derivedProjection` implies surjectivity of
`coverMatrix`, so the ordered eigenbasis lifts to `eigenbasisPoint`.
For each point \(z\) of the preimage torus, `scTorusPoints_square`
identifies its projected matrix with multiplication by a norm-one
element. Thus `eigenbasis_diagonalizes_geometric` expresses the matrix
in the eigenbasis as \(\operatorname{diag}(v,v^{-1})\), where \(v\) is
the eigenvalue at \(\tau\). This is the prescribed simple coroot at
\(v\). Injectivity of `coverMatrix` gives containment in the conjugated
pinned torus on points. `exists_eigenbasisIso` then applies the general
argument above. Finally `UpperRootCoordinates.hasUpperRootMaps` supplies
the scheme normalizer for the simple representative.
