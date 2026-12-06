# The induced `κ`-twisted trace decomposition

`Langlands.BaseChange.inducedKappaTwistedTraceDecomposition` proves
`Langlands.BaseChange.InducedKappaTwistedTraceDecompositionStatement.{u, uV}` for nonarchimedean
local fields of any characteristic. For `n > 0`, a block shape `B` of `n`, a continuous
`κ : Fˣ →* Circle`, and irreducible admissible representations `π_a` of the blocks, each with a
`κ`-intertwiner `A_a`, the twisted trace `tr(i(π)(φ) ∘ A)` of the normalized product induction
`i(π)` with its induced operator `A` equals `∑ᵢ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ)` for every Haar measure on
`GL_n(F)`. Here the `ρᵢ` are finitely many pairwise inequivalent irreducible admissible
representations with `κ`-intertwiners `A'ᵢ`, and the coefficients `cᵢ` are not all zero.
[Statement](InducedKappaTwistedTraceDecompositionStatement.md)

## Proof

The Lean proof applies `inducedKappaTwistedTraceDecompositionFromMultiplicityOne`, which proves
`InducedKappaStableMultiplicityOneStatement.{u, uV} → InducedKappaTwistedTraceDecompositionStatement.{u, uV}`,
to `inducedKappaStableMultiplicityOne`, which proves its premise.

- `inducedKappaStableMultiplicityOne` gives an irreducible smooth constituent `ρ₀` of `i(π)` with a
  `κ`-intertwiner and composition multiplicity one in `i(π)`. This is the constituent of
  Zelevinsky (1980), Proposition 8.4, found by the highest-derivative argument over every
  nonarchimedean local field. [Multiplicity one](InducedKappaStableMultiplicityOneProof.md)
- `inducedKappaTwistedTraceDecompositionFromMultiplicityOne` uses that the induced operator is a
  bijective `κ ∘ det`-twisted endomorphism of the admissible, finite-length `i(π)`. The constituent
  `ρ₀` splits off the twisted trace with coefficient `1`. The remainder lies in the span of the
  twisted traces of chosen representatives of the other `κ`-stable irreducible constituents, by
  Schur's lemma for admissible irreducibles. Uniqueness of Haar measure up to a scalar makes the
  identity hold for every Haar measure. [Reduction](InducedKappaTwistedTraceDecompositionReduction.md)

The nonzero coefficient is thus the coefficient `1` of the multiplicity-one constituent. The
statement's own Markdown sketches a route through the socle filtration and an invertible
multiplicity matrix, which the Lean proof does not follow.

## Sources

- A. V. Zelevinsky, *Induced representations of reductive p-adic groups. II. On irreducible
  representations of GL(n)*, Ann. Sci. École Norm. Sup. (4) 13 (1980), Theorem 6.1 (p. 188) and
  Proposition 8.4 (p. 196).
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups. I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), Introduction (p. 441): an arbitrary nonarchimedean
  local field.
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 2.6–2.7 (pp. 50–51): `κ`-intertwiners and the twisted traces
  `tr(π(φ) ∘ A)`.
