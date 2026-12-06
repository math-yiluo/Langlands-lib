# Proof of the reduction of MW §I.2 (1) for `GL_N(ℝ)` and `GL_N(ℂ)`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageReductionProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`.

## Statements

- `langlandsQuotientImageReduction : LanglandsQuotientImageReduction`, that is,
  `TemperedHolomorphyStatement → ReverseInducedKernelStatement →
  LanglandsQuotientImageStatement` (definition in the module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernel`).

Auxiliary lemmas:

- `isTemperedBlock_of_isDiscreteSeriesBlock`: if every discrete parameter `x` of `S` has
  `S.exponentRe x = 0`, a discrete series block (`IsDiscreteSeriesBlock S b t`) is tempered
  (`IsTemperedBlock S b`), with the one-element parameter list `[x]`.
- `isGKSubmodule_ker`: the kernel of a `(𝔤, K)`-map `A : InducedMap π s π' s'` is a
  `(𝔤, K)`-submodule of `I(π, s)`.
- `revPerm_inversion_nonneg`: if `i ↦ Re(s_i)` is antitone, then `0 ≤ Re(s_i - s_j)` for
  every inversion `(i, j)` of `Fin.revPerm` (`permutationInversions`).
- `langlandsQuotientImageFor_of`: for archimedean data `S` whose discrete parameters have
  exponent of real part `0`, `TemperedHolomorphyFor F S` and `ReverseInducedKernelFor F S`
  give `LanglandsQuotientImageFor F S`.

## Proof

`langlandsQuotientImageFor_of`. Let `δ` be irreducible admissible discrete series blocks and
`s` with antitone real parts. By `isTemperedBlock_of_isDiscreteSeriesBlock` the blocks are
tempered, and by `revPerm_inversion_nonneg` the inversions of `Fin.revPerm` satisfy the
hypothesis of `TemperedHolomorphyFor F S` (MW §I.1 (2)) for `σ = Fin.revPerm`. This gives that
`N(w, δ, ·)` is holomorphic at `s` and that each value `A` at `s` is nonzero. For such a value
`A`, its kernel is a `(𝔤, K)`-submodule (`isGKSubmodule_ker`); it is not everything, since
`ker A = ⊤` would make `A = 0` (`LinearMap.ker_eq_top`); and it contains every proper
`(𝔤, K)`-submodule by `ReverseInducedKernelFor F S` applied to `T = A`.

`langlandsQuotientImageReduction` applies `langlandsQuotientImageFor_of` to
`realParameterSystem`, whose discrete parameters (`IsRealUnitaryDiscreteBlock`) have real
exponent `0` by their first component, and to `complexParameterSystem`, whose discrete
parameters are defined by the vanishing of the real part of the exponent.

## Sources

The reduction follows the proof of C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.2 (1), printed p. 609, as described on the page of
the module `Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernel`.
