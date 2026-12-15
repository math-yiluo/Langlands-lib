# Proof of the left Speh-block splitting

`spehBlockLeftSplit` proves `SpehBlockLeftSplitStatement` (module `SpehPairDominationInputs`):
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3,
printed p. 623, for p-adic `F`. Splitting the first Speh block `J(δ, a, b)` of a pair into
`J(δ, a, c) × J(δ, c + 1, b)` reduces holomorphy of the normalized operator for the
transposition to holomorphy for the two shorter pairs at shifted parameters.

## The proof

Let `J = (J₀, J₁)` with `J₀` a Speh block for `(δ, k₁ + k₂ + 1)` of rank `(k₁ + k₂ + 2) n` and
`J₁` a Speh block for `(δ', k')`. Write `n = n₀ + 1`, `a = (k₁ + 1) n` and `b = (k₂ + 1) n`,
and let `V'` be `J₀` viewed as a representation of `GL_{a+b}(F)`.
`exists_spehBlock_split_embedding` (module `SpehBlockSplitTransport`) gives Speh blocks `ρ₀`
for `(δ, k₁)` and `ρ₁` for `(δ, k₂)` and an injective map `V' → I((ρ₀, ρ₁), x)` with
`x = (-(k₂ + 1)/2, (k₁ + 1)/2)`. The required blocks are `(ρ₀, J₁)` and `(ρ₁, J₁)`.

Given holomorphy of their operators at `(s₀ - (k₂ + 1)/2, s₁)` and `(s₀ + (k₁ + 1)/2, s₁)`,
`isNormalizedHolomorphicAt_of_firstBlockEmbedding` (module `ThreeBlockSplitDescent`) applied
to `π = (V', J₁)` on the shape `(a + b, (k' + 1) n')` gives holomorphy of `N((0 1), π, ·)` at
`s`. Its hypotheses are supplied as follows.

- Irreducibility and admissibility of `V'`, `J₁`, `ρ₀` and `ρ₁`:
  `isIrreducible_isAdmissible_of_isSpehBlock` and `isIrreducible_isAdmissible_of_heq`
  (module `SpehBlockSplitAssembly`).
- The splitting of the normalizing factors: `isPairFactorSplitting_spehLeft` (module
  `SpehBlockSplitFactors`), applied to the Speh quotients given by `isSpeh_of_isSpehBlock`
  and moved from `J₀` to `V'` by `IsPairFactorSplitting.congr_left`.

`isNormalizedHolomorphicAt_congr` (module `SpehBlockSplitFine`) then transports the conclusion
from `π` back to `J`, since `J` and `π` are heterogeneously equal.

The proof takes no hypothesis beyond those of the statement. The Langlands quotient image of
MW §I.2 (1) enters only at the strictly decreasing centered exponents of a Speh datum, through
`strictLanglandsQuotientImage`, inside `isSpeh_of_isSpehBlock` and
`SpehDatum.dual_isIrreducibleQuotient_of_strict`.
