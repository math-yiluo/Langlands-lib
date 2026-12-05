# The supercuspidal σ-lift converse

`cuspidalSigmaLiftExistence` proves `CuspidalSigmaLiftExistenceStatement` at
four independent universes. It applies
`cuspidalSigmaLiftExistence_of_descent_and_selfPair` to `sigmaDiscreteDescent`
and `sigmaLiftSelfPairLFactor`. In both inputs the upper carrier universe
is `max v uW`, the universe of the induced orbit product over the upper
field `E : Type v`. Discrete descent supplies the lower carrier in the
independently prescribed universe `uV`.

The reduction applies a real power of the determinant norm to make the
upper supercuspidal seed unitarizable. This preserves its exact period
`s`, which is positive because it divides the cyclic degree. The orbit
of the twisted seed gives an irreducible admissible σ-discrete product.
Discrete descent applied to an intertwiner of that product gives an
irreducible square-integrable representation over `F` and a
distributional lift with nonzero scalar.

The self-pair identity identifies the substitution `Q_E.comp (X ^ f)`
of the certified upper denominator with the product of the lower
denominators over all characters trivial on norms. Here `f` is the
positive residue degree. The upper product of pair factors for the
unitarizable orbit has no root at `q_E = q_F ^ f`. Evaluation at `q_F`
forces the untwisted lower denominator to be nonzero there. A lower
segment of length at least two would contribute a factor vanishing at
`q_F`, so the lower representation is supercuspidal.

The upper denominator has multiplicity `s` at `1`, from the diagonal
self-pairs of the `s` inequivalent constituents. Substitution by `X ^ f`
preserves that multiplicity because `X ^ f - 1` has a simple root at `1`.
The lower factors pair the representation with its norm-character-twisted
smooth dual. By duality each character contributes a simple root exactly
when its determinant twist fixes the lower representation up to isomorphism.
The finite character family contains every character trivial on norms once,
so the multiplicity gives
`Nat.card (normTwistStabilizer E π) = s`.

The inverse real determinant twist preserves the lower carrier,
supercuspidality and the twist stabilizer. The equivalence between the
twisted induced action and the induction of the twisted seed transports
the intertwiner and the distributional identity to the exact
`sigmaOrbitProduct σ s hn₁ P₁` of the original seed, with the same nonzero
scalar from descent.

The argument implements the segment length one case of Henniart–Lemaire
(2011), II.4.12, Remarque and Corollaire, printed pp. 96–97. Discrete
descent and the pair identity correspond to II.4.6(2) and (4), pp. 88–89.
The same-field pair factors come from II.3.5(i)–(iii), pp. 80–81, and
twisting and smooth duals from II.2.9, Remarques (4) and (5), pp. 70–71.
The characteristic-zero inputs also correspond to Arthur–Clozel (1989),
Chapter 1, Lemma 2.8 and Theorem 6.2(b), pp. 17 and 51, and §6.4,
Proposition 6.9(i), p. 60.
