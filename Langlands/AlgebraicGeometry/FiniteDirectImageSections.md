# Sections and cohomology of finite direct images

The global sections of a direct image identify with the sections of the original sheaf. The pullback map on sections is induced by the adjunction unit. When the sheaf is itself a direct image, composing the pullback with the counit recovers the sections identification by the adjunction triangle. The defining counit equation of the base-change map and the composition law for pullback of sections then give the commutative square on sections. Finite base change makes its vertical comparisons isomorphisms.

For an abelian sheaf in degree zero, the cohomology of a finite direct image identifies with the cohomology of the original sheaf. The Lean proof uses the exactness isomorphism from derived pushforward to pushforward of complexes, followed by Leray for derived global sections and the homology functor. Exact pushforward commutes with placing a sheaf in degree zero.

The cohomology comparison and the sections comparison after base change implement the finite-morphism argument in [Stacks Project, Proposition 59.55.2](https://stacks.math.columbia.edu/tag/03QP) and [Lemma 59.55.3](https://stacks.math.columbia.edu/tag/0959).
