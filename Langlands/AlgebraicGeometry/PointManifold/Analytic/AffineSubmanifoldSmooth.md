# Smoothness on an affine chart of a closed complex submanifold

`exists_isStandardSmoothOfRelativeDimension_away_of_submanifold` supplies the local smoothness
result used in `reducedSubmanifoldSmooth`. It assumes a standard smooth affine open of a
smooth complex scheme, an open, closed and preconnected piece of an embedded compact complex
manifold, and the ideal of functions vanishing on that piece over the affine open. It gives a
principal open of the quotient that contains the specified point and is standard smooth of
relative dimension equal to the manifold dimension.

The proof uses finite algebra generators to embed the affine complex points as a closed subset of a complex coordinate space. The regular functions restricted to the piece form a domain by the identity theorem. Algebraic dependence of any \(d+1\) regular functions follows from the Zariski-closed image hypothesis and holomorphic image dimension. These facts produce a finite projection whose differential on the chosen chart of the manifold is invertible.

The identity theorem gives density away from the discriminant of the projection. Open manifold charts give local holomorphic parametrizations there. At the specified point, the embeddings of the source and of the affine complex points give the neighborhood condition for the tangent-space comparison. Applying `exists_isStandardSmoothOfRelativeDimension_away_of_projection` to the coordinate algebra finishes the local argument.
