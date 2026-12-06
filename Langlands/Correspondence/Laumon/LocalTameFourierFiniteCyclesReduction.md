# The tame character formulas from the finite vanishing cycles

Laumon (1987), Proposition (2.5.3.1), printed p. 165, computes the local
Fourier transforms `F^(0,∞')`, `F^(∞,0')` and `F^(∞,∞')` of the trivial line
and of the nontrivial Kummer lines. This module derives the whole
proposition from one hypothesis, `FourierFiniteVanishingCyclesStatement`.
That is the Library's finite vanishing-cycles package for Proposition
(2.3.2.1)(i)–(iii), printed p. 160, at a finite target point. The module
does not prove it.

## Statement

`LocalFourierTameFiniteCyclesReductionStatement` is the Prop

```
FourierFiniteVanishingCyclesStatement → LocalFourierTameCharacterStatement
```

Here `FourierFiniteVanishingCyclesStatement` (module `FourierFiniteCycles`)
is a package of conditions, one for each finite extension `κ` of `k` and
each point `a` with values in `κ`:

- for perverse input `K`, the stalk at `(∞, s̄)` of the vanishing cycles
  `RΦ(B_K[1])` of the shifted kernel, and the vanishing cycles `RΦ_{η̄}(K')`
  of the transform, have cohomology only in degree `−1` (Proposition
  (2.3.2.1)(ii));
- there are compatible systems of vanishing-cycles maps on the strict
  finite chart and on the identity chart of the trait, and a family of
  third components of exchange triangles, such that for every `K`:
  `RΦ(B_K[1])` is zero on `A × s̄` (Proposition (2.3.2.1)(i)); the
  restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` is an isomorphism of
  complexes; it intertwines the actions of the arithmetic Galois group of
  the trait; and it is natural in `K` (a derived, equivariant form of
  Proposition (2.3.2.1)(iii)).

`LocalFourierTameCharacterStatement` (module
`LocalTameFourier`) is Proposition (2.5.3.1) for every compatible local
Fourier system `LocalFourierSystem k`. It has three formulas for the trivial
line (`E`, `E(-1)` and zero) and three for a nontrivial Kummer character
(two Gauss-sum lines and zero). The definition and its proof live in the
same module.

## Proof

`localFourierTameNearbyCharacter_of_finiteVanishingCycles` proves
`LocalFourierTameNearbyCharacterStatement`, the six formulas on the canonical
degree-one nearby stalks, from the hypothesis. Each clause is a theorem of
the Library:

| clause | theorem | module | further inputs |
|---|---|---|---|
| trivial, `(0,∞')` | `localFourierTrivialZeroInfinity_isEquivariantlyIsomorphic` | `LocalFourierTrivialZeroInfinity` | chart comparison |
| trivial, `(∞,0')` | `localFourierTrivialInfinityZero_isEquivariantlyIsomorphic` | `LocalFourierTrivialInfinityZero` | chart comparison, the hypothesis |
| trivial, `(∞,∞')` | `isZero_localFourierNearbyStalk_unit_infinityInfinity` | `LocalFourierTrivialInfinityVanishing` | chart comparison, stationary phase at `∞'` |
| Kummer, `(0,∞')` | `localFourierKummerZeroInfinity_isEquivariantlyIsomorphic` | `LocalFourierKummerZeroInfinity` | chart comparison |
| Kummer, `(∞,0')` | `localFourierKummerInfinityZero_isEquivariantlyIsomorphic` | `LocalFourierKummerInfinityZero` | chart comparison, the hypothesis |
| Kummer, `(∞,∞')` | `isZero_localFourierNearbyStalk_kummer_infinityInfinity` | `LocalFourierTameInfinityVanishing` | tame vanishing at `∞` |

Only the two `(∞,0')` clauses use the hypothesis. Both pass it to
`localFourierInfinityZeroNearby_isEquivariantlyIsomorphic_of_representative`
(module `LocalFourierInfinityZeroTransfer`). That theorem takes the package at
the target point `a = 0`, with its compatible vanishing-cycles systems and its
invertible, Galois-equivariant stalk comparison.

The further inputs are theorems too. The chart comparison
`LocalFourierChartComparisonStatement` (Lemme (2.4.2.1), printed p. 162) is
`localFourierChartComparison_proof`. The stationary phase at `∞'` is
`fourierInfinityStationaryPhase`. The tame vanishing at `∞` is
`tameFourierInfinityNearbyVanishing`.

`localFourierTameFiniteCyclesReduction` proves
`LocalFourierTameFiniteCyclesReductionStatement`. It applies
`localFourierTameNearbyReduction` (module
`LocalTameFourierNearbyReductionProof`) to these nearby formulas. That
theorem transports them along the comparison isomorphisms between the
nearby stalks and the stalks of any compatible local Fourier system.
