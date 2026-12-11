# The vanishing residue of MW §I.6.2, Lemma (i)

Module `Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidue`.

The theorem `spehDiscretePairResidue` proves `SpehDiscretePairResidueStatement` (module
`SpehDiscretePairInputs`) at all universe levels `uF`, `uV`. This is the vanishing-residue half
of the induction step in the proof of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §I.6.2, assertion (i), printed pp. 619–621. Over a p-adic field
`F`, let `δ`, `δ'` be irreducible unitarizable square-integrable representations that are
segment heads, `J₀` a Speh block for `(δ, k)` and `J₁` a block for `(δ', 0)`. Assume the
induction hypothesis `SpehDiscretePairHolomorphicBelow` for the Speh blocks of `δ` of length at
most `k`, and take a point `s` with `IsSpehDiscretePairPoint … k s`. Then the residue of the
normalized operator `N(σ, (J₀, J₁), ·)` at `s` along the polar hyperplane is zero. That residue
is `Q(s)` for any family `Q` regular at `s` with
`P₀.den · Q.num = Q.den · (1 − q^{−((s'₀ − s'₁) − (s₀ − s₁))}) · P₀.num`, where `P₀` is a
normalized presentation.

## Proof

The proof is one application of `spehDiscretePairResidue_of_inputs` (module
`SpehDiscretePairResidueReduction`), which derives `SpehDiscretePairResidueStatement` from the
three statements of the module `SpehDiscretePairResidueInputs`. The theorems applied are these
three statements:

- `spehDiscretePairOffPoleHolomorphy` (module `SpehDiscretePairOffPoleHolomorphyProof`) proves
  `SpehDiscretePairOffPoleHolomorphyStatement`: when the pole condition
  `1 ≤ k ≤ min(Δ.length, Δ'.length)` fails, `N(σ, J, ·)` is holomorphic at `s`, so the residue
  vanishes.
- `spehDiscretePairResidueImage` (module `SpehDiscretePairResidueImageProof`) proves
  `SpehDiscretePairResidueImageStatement`: under the pole condition, with `k = a + 1`, the
  residue composed with an injective intertwining map factors through
  `d × d' × J(δ, −a, 0)`. This is MW p. 620 together with Lemma I.6.1.
- `spehDiscretePairResidueHomVanishing` (module `SpehDiscretePairResidueHomVanishingProof`)
  proves `SpehDiscretePairResidueHomVanishingStatement`: every intertwining map from `I(J, s)`
  to that representation is zero. This is MW (5), proved in (6)–(8).

The proof uses neither `SpehDiscretePairHolomorphyStatement` nor any other statement whose proof
takes `SpehDiscretePairResidueStatement` as an input. Those statements are
`UnlinkedSpehPairStatement`, `SpehPairDominationHolomorphyStatement`,
`SquareIntegrableSegmentDiagramStatement`, `GenericSegmentDiagramStatement`,
`GenericSegmentImageStatement`, `SpehBlockHolomorphyStatement` and
`UnitaryHolomorphyStatement`. The theorem depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
