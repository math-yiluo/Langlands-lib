# Reduction of the rank-one regularity of the invariant integral to its analytic inputs

`Langlands.RealReductive.InvariantIntegralRegularityRankOneReductionStatement` is the
implication

```
(∀ R, RegularOrbitalWeightIntegrableStatement R) →
  CompactCartanInvariantIntegralStatement →
  ParametricCompactCartanInvariantIntegralStatement →
  ConstantTermContinuityStatement →
  InvariantIntegralLeviReductionStatement →
  InvariantIntegralRegularityRankOneStatement
```

at the universe levels `u` of the algebra `𝔸` and `v` of the group `G`. Its premises are
those of `InvariantIntegralRegularityReductionStatement` (the module
`Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionStatement`
describes them), in their general form; its conclusion is the rank-one form
`InvariantIntegralRegularityRankOneStatement` of S14.3 of the design note
`notes/representation/real-reductive-groups-design.md`, which adds to
`InvariantIntegralRegularityStatement` the hypothesis `R.HasSplitRankAtMostOne` (every
θ-stable Cartan subalgebra has split rank at most one). The statement asserts the implication
and does not assert any of its premises.

The premises are not restricted to split rank at most one: the compact-Cartan statements and the
Levi reduction are applied to Levi factors of the group, and the constant term to its
parabolic pairs, whatever their own split rank. Since `InvariantIntegralRegularityStatement`
implies `InvariantIntegralRegularityRankOneStatement` by instantiation,
`InvariantIntegralRegularityReductionStatement` implies this statement.

## Mathematical content

Under `HasSplitRankAtMostOne` a θ-stable Cartan subgroup `H` of `⁰G` is either compact, where
the compact-Cartan statement applies directly, or of split rank one, `H = T A_H` with
`dim A_H = 1`, where the Levi reduction expresses `F_f^H` through the invariant integral of the
compact Cartan subgroup `T` of the Levi factor and the constant term along a cuspidal parabolic
pair with one-dimensional split component (Wallach 1988, 7.4.8–7.4.10).

Sources: Wallach, *Real Reductive Groups I* (1988), Theorem 7.4.6, printed p. 247, and
7.4.8–7.4.10, printed pp. 248–250 (source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`); Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), §3.2, conditions I1–I4, printed
pp. 579–580, and §3.3, relation (*), printed p. 581 (source
`bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`).
