# Fourier rank formulas from the affine-line Euler–Poincaré formula

`FourierLocalRankEulerPoincareReduction` is the implication
`AffineLineEulerPoincareStatement.{u} → FourierLocalRankStatement.{u}`.
Its premise is the Grothendieck–Ogg–Shafarevich formula applied to the extension
by zero from the affine line to the projective line, as in Laumon (2.2.1.2) and
the proof of Proposition (2.3.1.1). Its conclusion is the signed stalk formula
over a finite extension and all six numbered formulas for `K` and
`K' = FTψ(K)`, where `ψ ≠ 1` and `K` has perverse Weil realization.
`fourierLocalRank_of_affineLineEulerPoincare` proves the implication.
[FourierRankComparisons.md](FourierRankComparisons.md), [FourierRanks.md](FourierRanks.md)

## Forward formulas

The proof applies `stalkRank_arithmeticFourier_baseChangePoint_eq_conductors`
to express the stalk rank of `K'` in terms of the conductors of `K` and the
twisted monodromy at infinity. Proper base change gives the negative compact
Euler characteristic of the kernel twist. The affine-line formula evaluates
it, and applying that formula on both base fields compares the combination of
generic rank and weighted local terms under constant extension.

The proof of (i)–(iii) uses `genericRank_arithmeticFourier_eq`,
`stalkRank_arithmeticFourier_of_ne_zero_eq` and
`stalkRank_arithmeticFourier_origin_eq`. These lemmas use the slope-one tensor
formula and a parameter at which the transform is lisse and the Swan conductor
of the twisted slope-one summand equals its rank. The lissity criterion follows
from `localTermsStatement`, `closedStalkVanishing` and
`punctualFreeSpecialization`. The perverse degree reduction at infinity follows
from `closedStalkVanishing` and `infinityMonodromyRank` via
`perverseInfinityDegree_of_inputs`. [FourierLocalRankReduction.md](FourierLocalRankReduction.md)

## Inverse formulas

`fourierSquareRanks` constructs an isomorphism between the Weil realizations of
`FTψ(FTψ(K))` and `(-1)^*K(-1)`. It applies the arithmetic–Weil Fourier comparison
twice (`commIsoTwice`), then uses weil-conjectures' Weil inversion
`nonempty_iso_fourierTransform_comp_self` and the realization comparison
`reflectionTwistRealizationIso`, built using `weilRealizationTateTwist`.
Rank invariance under isomorphism of Weil realizations and `reflectionTwistRank` give
`r(FTψ(FTψ(K))) = r(K)` and `r_x(FTψ(FTψ(K))) = r_y(K)` for `y = -x`.
[FourierInversionReduction.md](FourierInversionReduction.md), [WeilRealizationRanks.md](WeilRealizationRanks.md), [ReflectionTwistRank.md](ReflectionTwistRank.md)

`K'` has perverse Weil realization by `isCurvePerverse_arithmeticFourier`.
Applying (i) to `K'` and using the comparison of generic ranks gives (i)'.
In (ii)' the point under `a₁` is the reflection of the point under `−a₁`,
so applying (ii) to `K'` at `−a₁` gives the twist in the published statement.
The reflection fixes the origin, which gives (iii)' by applying (iii) to `K'`
there. [FourierBaseChangePoints.md](FourierBaseChangePoints.md)

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987), 131–210, Théorème (1.2.2.1),
p. 141, Théorème (1.3.2.3), p. 147, (2.2.1), p. 155, Théorème (2.2.1.2), p. 156,
and Proposition (2.3.1.1) and its proof, pp. 158–159.
