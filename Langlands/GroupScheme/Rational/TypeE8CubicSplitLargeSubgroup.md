# The reductive intersection for cubically split E₈

Module: `Langlands.GroupScheme.Rational.TypeE8CubicSplitLargeSubgroup`.

## Statements

`SplitPinning.exists_typeE7_endpointParabolic` concerns an affine, locally
finite-type, simply connected group `G` over a field `K` with a split pinning
`p` whose simple roots are numbered by `e : p.base.support ≃ Fin 8` so that
every pairing of simple roots is the Mathlib entry `CartanMatrix.E 8`. It
proves that `G` has Lie dimension 248 and that some cocharacter `ν` of the
pinned torus defines a parabolic subgroup `P(χ)` of Lie dimension 191, where
`χ` is `ν` followed by the torus inclusion. The centralizer `M` of `χ` has a
derived subgroup `D` which is simply connected, has Lie dimension 133 and
carries a split pinning numbered by `CartanMatrix.E 7`.

`TypeE8CubicSplitLargeSubgroupStatement` applies to an anisotropic, simply
connected, affine, locally finite-type group `G` over a field `k` of
characteristic zero, a Galois extension `K/k` of degree 3, and a split pinning
of the base change `G_K` numbered by `CartanMatrix.E 8`. It asserts a closed
connected reductive subgroup `H` of `G` of Lie dimension at least 77. The
derived subgroup `H'` of `H` is semisimple, and its base change `H'_K` has a
closed embedding into a simply connected group `D` over `K` of Lie dimension
133. This `D` has a split pinning numbered by `CartanMatrix.E 7`.
`typeE8CubicSplitLargeSubgroup` proves the statement through
`IsAnisotropic.exists_typeE8_cubicSplit_largeSubgroup`.

## Origin

This is the E₈ row of Lemma 6.32 in Platonov and Rapinchuk, *Algebraic
Groups and Number Theory* (1994), §6.8, printed p. 380 (PDF p. 390). There
`G` is split by a cyclic cubic extension `L/K` with generator `σ`. With `P`
the standard parabolic omitting one simple root, the group
`C = P ∩ σ(P) ∩ σ²(P)` satisfies `dim C ≥ dim G − 3 codim P`. The table on
p. 380 lists `dim G = 248`, `dim P = 191` and `dim C ≥ 77` for E₈. If `G` is
anisotropic, `C` is defined over `K` and reductive, with semisimple part
`H = [C, C]`. The registered source is
`platonov-rapinchuk-1994-algebraic-groups-number-theory`
(SHA-256 `c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).

The source does not state the embedding of `H` into the semisimple part of
the Levi subgroup in this form; it uses it for E₆ on p. 381 (an `A₅` must
embed into the semisimple part of `P`, of type `D₅`). Here the embedding over
the cubic field is kept as part of the conclusion.

## Proof

`SplitPinning.exists_typeE7_endpointParabolic` takes `ν` and the dimensions
248 and 191 from `typeE8ParabolicDimensions`. The cocharacter `ν` vanishes
on the simple roots numbered 0 to 6 and takes the value 1 on the root numbered 7,
the end of the long arm of the diagram (Bourbaki's `α₈`). The standard Levi
theorem `SplitPinning.standardLeviDerivedPinning` gives the simply connected
derived subgroup of the centralizer with a split pinning on these seven
vertices. Deleting the last row and column of `CartanMatrix.E 8` gives
`CartanMatrix.E 7`, so the numbering transfers. Its dimension 133 comes from
`typeE7ParabolicDimensions`.

`IsAnisotropic.exists_typeE8_cubicSplit_largeSubgroup` applies
`IsAnisotropic.exists_reductive_subgroup_of_parabolic_orbit` to this
parabolic of codimension 57. It yields a closed connected reductive subgroup
`H` of dimension at least `248 − 3 · 57 = 77` and a map of its base change
into the parabolic. Composing with the limit map onto the centralizer and
restricting to derived subgroups gives `H'_K → D`. This map is closed because
its composite with the closed inclusion of `D` is the composite of two closed
embeddings. `derivedSubgroupSemisimple` shows that `H'` is semisimple.
