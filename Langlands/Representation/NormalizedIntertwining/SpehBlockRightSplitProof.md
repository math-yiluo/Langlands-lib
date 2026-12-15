# Proof of the right Speh-block splitting

`spehBlockRightSplit` proves `SpehBlockRightSplitStatement` (module
`SpehPairDominationInputs`): Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS 22 (1989), §I.6.3, printed p. 623, for p-adic `F`. Splitting the second Speh block of a
pair into a block of length one and the remaining Speh block reduces holomorphy of the
normalized operator for the transposition to holomorphy for the two shorter pairs at shifted
parameters.

## The proof

Let `J = (J₀, J₁)` with `J₀` a Speh block for `(δ, k)` and `J₁` a Speh block for `(δ', k' + 1)`
of rank `(k' + 2) n'`. Write `n' = n₀ + 1`. After an equality of lengths, `J₁` is a Speh block
for `(δ', 0 + k' + 1)` (`isSpehBlock_of_heq`), so `exists_spehBlock_split_embedding` (module
`SpehBlockSplitTransport`) with `k₁ = 0` and `k₂ = k'` gives Speh blocks `ρ₀` for `(δ', 0)` and
`ρ₁` for `(δ', k')`, and an injective map from `W`, which is `J₁` viewed as a representation of
`GL_{n' + (k' + 1) n'}(F)`, into `I((ρ₀, ρ₁), x)` with `x = (-(k' + 1)/2, 1/2)`. The required
blocks are `(J₀, ρ₀)` and `(J₀, ρ₁)`.

Given holomorphy of their operators at `(s₀, s₁ - (k' + 1)/2)` and `(s₀, s₁ + 1/2)`,
`isNormalizedHolomorphicAt_of_secondBlockEmbedding` (module `ThreeBlockSplitDescent`) applied
to `π = (J₀, W)` gives holomorphy of `N((0 1), π, ·)` at `s`. Its hypotheses are supplied as
follows.

- Irreducibility and admissibility of `J₀`, `W`, `ρ₀` and `ρ₁`:
  `isIrreducible_isAdmissible_of_isSpehBlock` and `isIrreducible_isAdmissible_of_heq`
  (module `SpehBlockSplitAssembly`).
- The splitting of the normalizing factors: `isPairFactorSplitting_spehRight` (module
  `SpehBlockSplitFactors`), applied to the Speh quotients given by `isSpeh_of_isSpehBlock`
  and moved from `J₁` to `W` by `IsPairFactorSplitting.congr_contragredient`.

`isNormalizedHolomorphicAt_congr` (module `SpehBlockSplitFine`) then transports the conclusion
from `π` back to `J`.

The proof takes no hypothesis beyond those of the statement. The Langlands quotient image of
MW §I.2 (1) enters only at the strictly decreasing centered exponents of a Speh datum, through
`strictLanglandsQuotientImage`.
