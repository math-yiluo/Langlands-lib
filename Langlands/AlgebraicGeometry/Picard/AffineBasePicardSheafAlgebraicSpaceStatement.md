# The Picard algebraic space over an affine base

`Langlands.AlgebraicGeometry.Picard.AffineBasePicardSheafAlgebraicSpaceStatement`
concerns a proper flat morphism \(f\colon X\to\operatorname{Spec}R\) of
finite presentation with geometrically reduced and geometrically connected
fibres. Lean expresses finite presentation here by `LocallyOfFinitePresentation`
together with the quasi-compactness and quasi-separatedness included in properness.

The fppf sheaf `AlgebraicGeometry.picardFunctor f` is an algebraic space. It has
an étale surjective scheme atlas \(U\to\operatorname{Pic}_{X/R}\) whose structure
morphism to \(\operatorname{Spec}R\) is locally of finite type.

## Source

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990),
`bosch-lutkebohmert-raynaud-1990-neron-models`, §8.3, Theorem 1 and the paragraph
following it (printed p. 223, PDF p. 230). The theorem assumes cohomological
flatness in dimension zero. The following paragraph gives geometrically
reduced fibres as a sufficient condition for that hypothesis. This formulation
uses an affine base and assumes geometrically connected fibres as well. In
this case the structure sheaf pushes forward to the base structure sheaf
universally, and the smooth relative automorphism scheme for a line bundle is
the multiplicative group.
