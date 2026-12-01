# A representation containing no simple type contains a split type

Module: `Langlands.BushnellKutzko.SplitTypeExistenceProof`.

`splitTypeExistence` proves `SplitTypeExistenceStatement` (module
`SplitTypeExistenceStatement`) at its three independent universes: `uF` for the
local field, `uπ` for the space of `π` and `uρ` for the space of a type. Let `F`
be a nonarchimedean local field, `N > 0`, `ψF` an additive character of `F`
satisfying `IsBKAdditiveCharacter` (trivial on the maximal ideal, nontrivial on
the valuation ring), and `π` an irreducible smooth complex representation of
`GL_N(F)`; admissibility is not assumed. If `π` contains (`ContainsType`) no
pair `(K, ρ)` with `IsGLSimpleType ψF ρ`, then `π` contains a pair `(K, ρ)` with
`IsGLSplitType ψF ρ`, for the same `ψF`.

## The proof

The theorem is the term

```
splitTypeExistenceReduction levelZeroTypeContainment positiveLevelInitialStep
  zeroDepthCharacterStep positiveDepthCharacterStep
```

`splitTypeExistenceReduction` (module `SplitTypeExistenceSteps`) proves
`SplitTypeExistenceReductionStatement`: the four step statements of that module,
one for each branch of the proof of Bushnell and Kutzko, imply
`SplitTypeExistenceStatement` at the same universes. The other four terms prove
the four steps:

- `levelZeroTypeContainment` (module `LevelZeroTypeContainmentProof`) proves
  `LevelZeroTypeContainmentStatement`: if `π` has a nonzero vector fixed by
  `U^1(𝔄)` for some hereditary order `𝔄`, it contains a simple type or a split
  type of level `(0, 0)`.
- `positiveLevelInitialStep` (module `PositiveLevelInitialStepProof`) proves
  `PositiveLevelInitialStepStatement`: if `π` has no such vector for any `𝔄`,
  it contains a split type of level `(x, x)` with `x > 0`, or a simple
  character `θ ∈ C(𝔄, m, β)` of some simple stratum `[𝔄, n, m, β]` with
  `m ≥ 0`.
- `zeroDepthCharacterStep` (module `ZeroDepthCharacterStepProof`) proves
  `ZeroDepthCharacterStepStatement`: a contained simple character
  `θ ∈ C(𝔄, 0, β)` gives a contained simple type or a contained split type of
  level `(x, 0)`.
- `positiveDepthCharacterStep` (module `PositiveDepthCharacterStepProof`) proves
  `PositiveDepthCharacterStepStatement`: a contained simple character
  `θ ∈ C(𝔄, m, β)` with `m > 0` gives a contained split type of level `(x, y)`
  with `x > y > 0`, or a contained simple character of strictly smaller
  normalized depth `m / e(𝔄)`.

All four step proofs enter at the universes `uF, uπ, uρ` of the target, which
Lean infers from the type of the reduction.

Inside the reduction, the fourth step is iterated. The normalized depths
`m / e(𝔄)` of contained simple characters lie in `(1 / N!) ℤ_{≥ 0}`, because
every period `e(𝔄)` is at most `N`. The iteration is therefore a strong
induction on the natural number `m · (N! / e(𝔄))`, and it ends with a split
type or at depth zero, where the third step applies. The hypothesis that `π`
contains no simple type excludes the simple-type alternatives of the first and
third steps. Each remaining alternative is one of the four level cases
`(x, x)`, `(0, 0)`, `(x, y)` and `(x, 0)` of the disjunction `IsGLSplitType`.

The source chooses a contained simple character of minimal normalized depth and
derives a contradiction from the descent. The strong induction replaces that
choice; the mathematical content of each branch is that of the source.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact
open subgroups*, Annals of Mathematics Studies 129 (1993), Theorem (8.1.5),
printed p. 267, and its proof with (8.1.6)–(8.1.15), printed pp. 267–275
(PDF pp. 279–287); Definitions (8.1.1)–(8.1.4) of split types, printed
pp. 266–267 (PDF pp. 278–279). Literature ID
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
