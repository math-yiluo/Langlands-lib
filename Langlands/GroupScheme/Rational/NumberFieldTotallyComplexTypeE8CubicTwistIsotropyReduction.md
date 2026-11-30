# Isotropy of cubic pure twists of quasi-split E₈, given E₆ isotropy

Module:
`Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE8CubicTwistIsotropyReduction`.

## Statement

```lean
def NumberFieldTotallyComplexTypeE8CubicTwistIsotropyReductionStatement : Prop :=
  NumberFieldTotallyComplexTypeE6IsotropyStatement.{u} →
    NumberFieldTotallyComplexTypeE8CubicTwistIsotropyStatement.{u}
```

The premise `NumberFieldTotallyComplexTypeE6IsotropyStatement` (module
`Rational/NumberFieldTotallyComplexTypeE6Isotropy`) says that no simply
connected absolutely almost-simple group of type E₆ over a totally complex
number field is anisotropic; the Cartan type is given by actual Tits index
data and a numbering by `CartanMatrix.E 6`. The conclusion
`NumberFieldTotallyComplexTypeE8CubicTwistIsotropyStatement` (module
`Rational/NumberFieldTotallyComplexTypeE8CyclicReduction`) concerns a totally
complex number field `K`, a quasi-split, simply connected, absolutely
almost-simple group `G` of type E₈ over `K` and a Galois extension `L/K` of
degree 3. Every twist `H` of `G` by a cocycle on `Spec L → Spec K`, acting by
conjugation, contains a closed copy of `𝔾_m`.

`numberFieldTotallyComplexTypeE8CubicTwistIsotropyReduction` proves the
statement. The proof does not use the hypothesis that `G` is absolutely almost
simple.

## Origin

This is the case `p = 3` for E₈ in the proof of Theorem 6.29 of Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, printed pp.
381–382 (PDF pp. 391–392). After treating E₆ and E₇, the source states on p.
382 that for groups of type E₈ the argument is analogous. If the twisted group
is anisotropic, Lemma 6.32 (printed pp. 380–381) gives a semisimple subgroup
of a type other than a product of type-A factors, and the theorems in lower
rank of Theorem 6.26 (printed pp. 352–356) show it is isotropic. Here only the
isotropy of E₆ is kept as a hypothesis. The other lower-rank cases are proved
in the imported modules, and an E₇ subgroup is treated by the cubic E₇
argument, because it fills the E₇ derived Levi. The registered source is
`platonov-rapinchuk-1994-algebraic-groups-number-theory` (SHA-256
`c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`).

## Proof

The local identification of the twist gives an isomorphism `G_L ≅ H_L`. Simple
connectedness passes from `G` to `G_L` and descends from `H_L` to `H`.
`quasiSplitTypeE8Splitting` gives a split maximal torus of `G`; its base
change transports to a split maximal torus of `H_L`. An actual Tits index of
`H` exists, and the isomorphism over a separable closure identifies its Cartan
entries with those of `G`, so they are numbered by `CartanMatrix.E 8`.
`TitsIndexData.exists_numbered_splitPinning` then gives a split pinning of
`H_L` numbered by `CartanMatrix.E 8`.

The trialitarian input
`NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement` is obtained
from
`numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit`,
`numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing` and
`totallyComplexQuasiSplitTrialitarianCocycleVanishing`.

Suppose `H` is anisotropic and apply `typeE8CubicSplitFactorDichotomy`. In the
first alternative the finite separable extension of `K` is a totally complex
number field. By
`TitsIndexData.hasCartanMatrix_E6_or_E7_of_rankSeven_anisotropic_nonTypeA` the
anisotropic factor has type E₆ or E₇. Type E₆ contradicts the premise, and
type E₇ is excluded by the alternative. In the second alternative the
semisimple subgroup of dimension at least 133 embeds over `L` into the
133-dimensional E₇ derived Levi, and
`not_isAnisotropic_of_cubicBaseChange_closed_typeE7` contradicts its
anisotropy. Hence `H` is not anisotropic. A coordinate copy of the
multiplicative group in a nonzero closed split torus of `H` gives the desired
closed subgroup.
