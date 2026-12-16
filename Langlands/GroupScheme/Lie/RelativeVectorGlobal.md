# Relative Lie schemes with equivariant affine charts

`RelativeVectorStatement` asserts existence of a `RelativeVector G` for an
affine group scheme over an arbitrary scheme `S`. This includes smooth affine
group schemes. The model represents the identity kernel on split thickenings
of all tests and carries the left action by conjugation.

For **any** such model `V` and any `b` from `Spec R` to `S`, let `H` be
the base change of `G` along `b`. The assertion gives a unique isomorphism
from `vectorScheme H` to the pullback of `V.X` satisfying
`IsRelativeVectorPullChart`. Given a kernel point over an `R`-algebra `A`,
use `vectorPoints`, the isomorphism and the pullback adjunction to obtain a
point of `V.X`. The resulting kernel map, precomposed with
`affineThickeningMap A`, must be the given map from `Spec A[ε]` to `H`
followed by projection to `G`.

Every action satisfying `RepresentsAdjoint` on `vectorScheme H` must be
equivariant under this isomorphism for the pullback of `V.adjointAction`
on **all** scheme tests. The chart must also agree with the composite of
the affine comparison to any model `W` for `H` and the base change
comparison from `W.X` to the pullback of `V.X`.

## Origin

The geometric motivation is the relative Lie scheme and adjoint action of
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1 pp. 8–9, §1.3.3 p. 11 and §2.1 p. 29. This formulation
combines Zariski locality in `RelativeVector`, affine representability in
`RelativeVectorAffine` and pullback compatibility in `RelativeVectorBaseChange`.
Representability and these comparisons use affineness. The separate question
of finite locally free coordinates in the smooth affine case is addressed by
`VectorBundleStatement`.
