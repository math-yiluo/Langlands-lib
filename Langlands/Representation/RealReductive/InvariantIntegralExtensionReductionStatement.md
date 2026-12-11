# Reduction of the smooth extension of the invariant integral to its analytic inputs

`Langlands.RealReductive.InvariantIntegralExtensionReductionStatement` is the implication

```
(∀ R, RegularOrbitalWeightIntegrableStatement R) →
  CompactCartanInvariantIntegralStatement →
  ParametricCompactCartanInvariantIntegralStatement →
  ConstantTermContinuityStatement →
  InvariantIntegralLeviReductionStatement →
  InvariantIntegralJumpRelationStatement →
  InvariantIntegralExtensionStatement
```

at the universe levels `u` of the algebra `𝔸` and `v` of the group `G`. The first five premises
are those of `InvariantIntegralRegularityReductionStatement` (the module
`Langlands.Representation.RealReductive.InvariantIntegralRegularityReductionStatement`
describes them). The sixth is Harish-Chandra's jump relation
`InvariantIntegralJumpRelationStatement`: at a semiregular point `x` of the wall of a
noncompact imaginary root `α` of a θ-stable Cartan subalgebra `𝔥`, the one-sided limits of
every derivative `∂(u) F_f^H` along the curve `x exp(tT)` exist, and their difference is a
nonzero constant times a derivative `∂(c_α u) E'` at a point over `x` of any smooth extension
`E'` of the invariant integral of the Cayley transform `𝔥'` of `𝔥` by `α` (Bouaziz 1994,
condition I3; Knapp 1986, (11.36)). The statement asserts the implication and does not assert
any of its premises.

## The conclusion

`InvariantIntegralExtensionStatement` (S14.4 of the design note
`notes/representation/real-reductive-groups-design.md`): if the regular orbital integrals of a
Schwartz function `f` vanish on every θ-stable Cartan subgroup of split rank larger than that
of `H`, then `F_f^H` extends from the regular set to a function on the whole ρ-cover `H̃` that
is smooth, has finite weighted seminorms `sup_{H̃} (1 + σ)^r |∂(u) E|`, and has compact support
when `f` has.

## Mathematical content

The regularity statement S14.3, which follows from the first five premises, gives smoothness of
`F_f^H` on the set where no noncompact imaginary root character is trivial, with bounded
derivatives. Under the vanishing hypothesis the invariant integral of every Cayley transform
`𝔥'` vanishes on the regular set, so the zero function is a smooth extension of it, and the
jump relation shows that every derivative of `F_f^H` has equal one-sided limits at the
semiregular points of the noncompact walls. With the bounds on the derivatives the extension
across the walls and across their intersections follows (Knapp 1986, §XI.4, item (3), and
§XI.6; Bouaziz 1994, Théorème 3.3.1).

Sources: Knapp, *Representation Theory of Semisimple Groups* (1986), §XI.4, printed
pp. 402–403, and §XI.6, printed pp. 407–410 (source
`knapp-1986-representation-theory-semisimple-groups`, SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`); Bouaziz, *Intégrales
orbitales sur les groupes de Lie réductifs* (1994), condition I3, printed p. 580, and Théorème
3.3.1, printed p. 582 (source `bouaziz-1994-real-group-orbital-integrals`, SHA-256
`cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`).
