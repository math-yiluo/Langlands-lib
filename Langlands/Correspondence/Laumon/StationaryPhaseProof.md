# Stationary phase at Fourier infinity

The module `Langlands.Correspondence.Laumon.StationaryPhaseProof` proves
`Langlands.Henniart.Laumon.FourierInfinityStationaryPhaseStatement` as the theorem
`fourierInfinityStationaryPhase`, in the universe `u` of the statement.

## Statement

For a finite field `k`, a prime `ℓ` different from the characteristic of `k` and a nontrivial
additive character `ψ` of `k` with values in `PadicAlgCl ℓ`, an algebraic closure of `ℚ_ℓ`, the statement has two parts. Write `B_K` for the
shifted extended Fourier kernel of a bounded constructible complex `K` on the affine line,
pulled back to the chart at the target point `∞′`.

1. For every perverse `K`, the generic monodromy at `∞′` of the transform (the nearby cycles
   `infiniteFourierTargetNearbyCycles` at the target point) and the stalks of the vanishing
   cycles of `B_K` at the geometric points over the target point have cohomology only in
   degree `−1`.
2. There are vanishing-cycles maps `S` on the chart at infinity with `S.IsSystem` such that
   every `K` satisfies `IsInfiniteFourierStationaryPhase`: the nearby cycles of `B_K` map
   isomorphically to its vanishing cycles, which vanish over every open of lissity `U` of `K`,
   and the generic monodromy is the product of the stalks of the vanishing cycles at the points
   outside `U`, compatibly with the arithmetic Galois action, which permutes these points, and
   naturally in `K`.

This is a derived formulation of Laumon (1987), Proposition (2.3.3.1) (printed p. 161),
stated for every bounded constructible `K`, with the degree `−1` assertions for perverse `K`.
Laumon's proof uses the exchange of nearby cycles with the derived direct image under a
proper morphism, SGA 7 XIII (2.1.7.1) (printed p. 101), to identify the generic Fourier
stalk at `∞′` with the derived global sections of the nearby cycles of the kernel on the
special fibre. Those nearby cycles agree with the vanishing cycles, because the kernel
restricts to zero on the special fibre. The vanishing cycles vanish over the lissity open
(part (i)), so they are supported on the finitely many geometric points outside it, and
this finite support produces the product of stalks. For perverse `K` the factors sit in
degree `−1`. Grouping the factors at the geometric points over a closed point `s` of the
singular locus into one Galois orbit gives Laumon's induced summand
`Ind_{G_{s×∞′}}^{G_{∞′}} R⁻¹Φ_{(s̄, ∞̄′)}`, and the factor at the point at infinity of the
source line gives his last summand `R⁻¹Φ_{(∞̄, ∞̄′)}`.

## Proof

The theorem is one application of the reduction
`fourierInfinityStationaryPhase_of_chart_inputs` (module `StationaryPhaseReduction`), which
proves `FourierInfinityStationaryPhaseReductionStatement`: chart acyclicity at infinity
(`InfiniteFourierChartAcyclicityStatement`) and the vanishing-cycles triangle statement
(`VanishingCyclesTriangleStatement`) imply `FourierInfinityStationaryPhaseStatement`.
Its two inputs are supplied as follows.

- Chart acyclicity at infinity is the theorem `infiniteFourierChartAcyclicity` (module
  `InfiniteChartAcyclicityProof`).
- The vanishing-cycles triangle statement is the theorem `vanishingCyclesTriangle` (module
  `VanishingCyclesTriangleProof`).

The reduction uses only the second part of the triangle statement, the existence of a system
`S` with `S.IsSystem`, together with the invertibility of the trait restriction at
infinity (`isIso_infiniteFourierTraitRestrictionMap`). The mathematical argument is described on
the page of `StationaryPhaseReduction`.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), Proposition (2.3.3.1), p. 161.
- P. Deligne, *Le formalisme des cycles évanescents*, SGA 7 II, Exposé XIII, (2.1.7.1),
  p. 101.
