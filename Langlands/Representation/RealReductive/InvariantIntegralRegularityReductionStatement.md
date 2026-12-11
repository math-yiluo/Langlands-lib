# Reduction of the regularity of the invariant integral to its analytic inputs

`Langlands.RealReductive.InvariantIntegralRegularityReductionStatement` is the implication

```
(∀ R, RegularOrbitalWeightIntegrableStatement R) →
  CompactCartanInvariantIntegralStatement →
  ParametricCompactCartanInvariantIntegralStatement →
  ConstantTermContinuityStatement →
  InvariantIntegralLeviReductionStatement →
  InvariantIntegralRegularityStatement
```

at the universe levels `u` of the algebra `𝔸` and `v` of the group `G`. The first premise
quantifies over every linear real reductive group `R : RealReductiveGroup 𝔸 G` with `𝔸` in
universe `u` and `G` in universe `v`; the other four statements quantify over all such groups
themselves. The statement asserts the implication and does not assert any of its premises.

## The premises

- `RegularOrbitalWeightIntegrableStatement R` (module
  `Langlands.Representation.RealReductive.RegularOrbitalWeightIntegrableStatement`): for an
  inner-type group, at a regular element `γ` of `⁰G` there is `r ≥ 0` such that the orbit
  function of the weight `Ξ (1 + σ)^{-r}` is integrable on `Z₀(γ)\⁰G` for every choice of
  orbital measures.
- `CompactCartanInvariantIntegralStatement`: on a compact Cartan subgroup `T` of `⁰G`, the
  invariant integral `F_f^T` of a Schwartz function `f` is smooth on the regular set of the
  ρ-cover, a finite sum of Schwartz seminorms of `f` bounds its weighted seminorms there, and
  it extends smoothly across the walls of the compact roots (Wallach 1988, Theorem 7.4.6).
- `ParametricCompactCartanInvariantIntegralStatement`: the same theorem for a smooth family
  `a ↦ u_a` of Schwartz functions on `⁰G` with parameter in a finite-dimensional real normed
  space `V`, whose derivatives in `a` are Schwartz functions with seminorms bounded locally
  uniformly in `a`. The function `(x, a) ↦ F_{u_a}^T(x)` is jointly smooth on the regular set
  times `V`, with derivatives in `a` the invariant integrals of the derivatives of `u`. The same
  finite sums of seminorms bound the derivatives in `a`, and the function extends jointly
  smoothly across the walls of the compact roots (Wallach 1988, Theorem 7.4.6, applied in
  7.4.10). For a constant family it gives the previous premise
  (`CompactCartanInvariantIntegralOfParametricStatement`).
- `ConstantTermContinuityStatement`: the constant term `(f̄)^P` of the `K`-conjugation average
  of a Schwartz function along a parabolic pair `P = MAN` is smooth on the Levi slice, its
  derivatives along `𝔞 ∩ ⁰𝔤` are Schwartz functions on `⁰L = M`, and their weighted seminorms
  are bounded by Schwartz seminorms of `f` uniformly in the split coordinate (Wallach 1988,
  7.2.1, Theorem (2), with 7.4.4).
- `InvariantIntegralLeviReductionStatement`: for a θ-stable Cartan subalgebra `𝔥`, a parabolic
  pair `P` whose split component is `𝔥 ∩ 𝔭` and a positive system adapted to `P`, the invariant
  integral `F_f^H` at a regular point `(t exp Y, z)` equals `c (z e^{−ρ(Y)} / w) F_{u_Y}^T(t, w)`
  with `u_Y(m) = (f̄)^P(m exp Y)` and `F^T` the invariant integral of the Levi group (Wallach
  1988, 7.4.8–7.4.10).

## The conclusion

`InvariantIntegralRegularityStatement` (S14.3 of the design note
`notes/representation/real-reductive-groups-design.md`): for a θ-stable Cartan subalgebra `𝔥`
of a group with connected real points, a positive system `P`, compatible measures and a
Schwartz function `f` on `⁰G`, the orbital integrals converge absolutely at the regular points;
`F_f = R.invariantIntegral 𝔥 P ν f` extends smoothly to the set `H̃''` where no imaginary root
character is trivial, with seminorm bounds by finitely many Schwartz seminorms of `f`; `F_f`
has compact support when `f` has; it extends smoothly across the walls of the compact imaginary
roots; and it transforms under the normalizer of `H` by the imaginary signature and the sign of
the real and complex roots.

## Mathematical content

This is Harish-Chandra's derivation of the properties of the invariant integral on an
arbitrary Cartan subgroup from the compact case, as in Wallach 1988, 7.4.8–7.4.10: write
`H = T A_H`, choose a cuspidal parabolic pair with split component `𝔥 ∩ 𝔭` and express `F_f^H`
through the invariant integral of the Levi factor applied to the slices of the constant term.
The slices of the constant term form a smooth family in the split coordinate, to which the
compact case for the Levi factor applies in its parametric form: it gives smoothness jointly in
the `T`- and `A_H`-directions, the seminorm bounds, and the extension across the compact walls.
The uniformity in the `A_H`-direction comes from the continuity of the constant term. Absolute convergence comes from the domination of a Schwartz function by
`Ξ (1 + σ)^{-r}`. The normalizer relations are algebraic.

Sources: Wallach, *Real Reductive Groups I* (1988), Theorem 7.4.6, printed p. 247, and
7.4.8–7.4.10, printed pp. 248–250 (source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`); Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), §3.2, conditions I1–I4, printed
pp. 579–580, and §3.3, relation (*), printed p. 581 (source
`bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`).
