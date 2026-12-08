# GAGA for morphisms of smooth proper complex schemes

`Langlands.AlgebraicGeometry.PointManifold.properHolomorphicMapAlgebraicity`
proves [ProperHolomorphicMapAlgebraicityStatement](ProperHolomorphicMapStatement.md).
For smooth proper schemes `X` and `Y` over `Spec ℂ`, a holomorphic map `f`
between their complex points is induced by a morphism `g : X ⟶ Y` over
`Spec ℂ` with `p ≫ g = f p` for every complex point `p` of `X`.

The proof applies `properHolomorphicMapAlgebraicity_of_compactImmersion` to
`compactImmersionZariskiClosed`. The [graph reduction](ProperHolomorphicMapReduction.md)
presents the graph of `f` as an injective holomorphic immersion of the compact
manifold of complex points of `X` into the complex points of `X ×_ℂ Y`.
[Chow's theorem for compact immersed manifolds](CompactImmersionZariskiClosed.md)
identifies that graph with the complex points of a Zariski-closed subset of
the product. The reduction then uses `exists_hom_of_isClosed_graph` to obtain
`g`.

The graph argument comes from J.-P. Serre, *Géométrie algébrique et géométrie
analytique*, Ann. Inst. Fourier 6 (1956), §19, Proposition 15 (printed
pp. 29–30, literature ID `serre-1956-gaga`). The Lean proof uses the immersed
manifold form of Proposition 14 and the algebraic closed graph theorem.
