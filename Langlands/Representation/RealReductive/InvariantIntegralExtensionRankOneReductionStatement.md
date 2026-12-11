# Reduction of the rank-one smooth extension of the invariant integral to its analytic inputs

`Langlands.RealReductive.InvariantIntegralExtensionRankOneReductionStatement` is the
implication

```
(∀ R, RegularOrbitalWeightIntegrableStatement R) →
  CompactCartanInvariantIntegralStatement →
  ParametricCompactCartanInvariantIntegralStatement →
  ConstantTermContinuityStatement →
  InvariantIntegralLeviReductionStatement →
  InvariantIntegralJumpRelationStatement →
  InvariantIntegralExtensionRankOneStatement
```

at the universe levels `u` of the algebra `𝔸` and `v` of the group `G`. Its premises are
those of `InvariantIntegralExtensionReductionStatement` (the module
`Langlands.Representation.RealReductive.InvariantIntegralExtensionReductionStatement`
describes them), in their general form; its conclusion is the rank-one form
`InvariantIntegralExtensionRankOneStatement` of S14.4 of the design note
`notes/representation/real-reductive-groups-design.md`, which adds to
`InvariantIntegralExtensionStatement` the hypothesis `R.HasSplitRankAtMostOne` (every θ-stable
Cartan subalgebra has split rank at most one). The statement asserts the implication and does
not assert any of its premises.

Since `InvariantIntegralExtensionStatement` implies `InvariantIntegralExtensionRankOneStatement`
by instantiation, `InvariantIntegralExtensionReductionStatement` implies this statement.

## Mathematical content

Under `HasSplitRankAtMostOne`, when `H` has split rank one the vanishing hypothesis of S14.4 is
empty and `H` has no noncompact imaginary root (its Cayley transform would have split rank two),
so the extension is the smooth extension across the compact walls given by the regularity
statement. When `H` is compact the vanishing hypothesis concerns the Cartan subgroups of split
rank one, and the jump relation at the noncompact imaginary roots, whose Cayley transforms have
split rank one, shows that the derivatives of `F_f^H` have no jumps across the noncompact walls
(Knapp 1986, §XI.4, item (3)).

Sources: Knapp, *Representation Theory of Semisimple Groups* (1986), §XI.4, printed
pp. 402–403 (source `knapp-1986-representation-theory-semisimple-groups`, SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`); Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), condition I3, printed p. 580, and Théorème
3.3.1, printed p. 582 (source `bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`).
