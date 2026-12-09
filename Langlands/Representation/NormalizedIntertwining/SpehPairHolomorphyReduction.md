# Reduction of MW §I.6.3 (ii) to the rank-one step and the irreducibility criterion

Module `Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReduction`. It
states two lemmas used by Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS
(4) 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`; PDF page = printed page − 603),
in the proof of their Lemma I.6.3, and the implication that derives Lemma I.6.3 (ii) from
them and from Lemmas I.4 (i) and I.6.3 (i). The setting is a \(p\)-adic field. The file
states these three propositions and contains no proof.

Let `F` be a \(p\)-adic field with its canonical topology, `ψ` a unitary additive character
of `F` and `ν` a Haar measure on `F` self-dual for `ψ`. All representations are smooth and
complex, with values in `SmoothRep.{0, uF, max uF uV}`. Write `π[x]` for the twist of `π`
by `|det|^x` and `×` for normalized parabolic induction.

## Common data

The data are those of the module `SpehPairHolomorphy`:

- `δ` and `δ'` are irreducible unitarizable square-integrable representations of `GL_n(F)`
  and `GL_{n'}(F)`, `n, n' > 0`.
- *Speh blocks.* For `k, k' ∈ ℕ`, `J = (J 0, J 1)` are blocks on the shape
  `Shahidi.twoBlocks ((k + 1)n) ((k' + 1)n')`. The block `J 0` is isomorphic
  (`Representation.Equiv`) to the range of some value `A` (`IsNormalizedValue`) of the
  normalized operator `N(w, δ[k/2] ⊗ δ[k/2 − 1] ⊗ ⋯ ⊗ δ[−k/2], 0)`, where `w` is
  `Fin.revPerm` on `BlockShape.uniform (k + 1) n` and the exponents are `j ↦ k/2 − j`.
  Likewise `J 1` for `δ'` and `k'`. These hypotheses are word for word those of
  `SpehPairDominationHolomorphyStatement` and `UnlinkedSpehPairStatement`. In MW's
  notation (§I.5, printed p. 612) `J 0` is `J(δ, −k/2, k/2)`, and its twist `J[c]` is
  `J(δ, c − k/2, c + k/2)`.
- `σ` is the transposition `Equiv.swap 0 1` of the two blocks and `s = (c, c') ∈ ℂ²`.
  `N(σ, J, ·)` is the normalized intertwining operator, holomorphy at a point is
  `IsNormalizedHolomorphicAt` (module `Normalized`), and the induced representation
  `I(J, s)` (`induced`) is `J[c] × J'[c']`, where `J' = J 1`.

Neither of the two lemmas below uses the parameters `(ρ, t)`, `(ρ', t')` of `δ`, `δ'`.

## `SpehPairRankOneHolomorphyStatement` (first step of the proof of I.6.3)

Let `π = (δ, δ')` be blocks on `Shahidi.twoBlocks n n'` (in Lean, any blocks `π` with
`π 0 = δ` and `π 1 = δ'`). If for all `j ≤ k` and `j' ≤ k'` the operator `N(σ, π, ·)` is
holomorphic at `(c + k/2 − j, c' + k'/2 − j')`, then `N(σ, J, ·)` is holomorphic at
`s = (c, c')`.

This is the first paragraph of MW's proof of Lemma I.6.3 (printed p. 622). They embed
`J(δ, a, b) ↪ δ[a] × ⋯ × δ[b]` and `J(δ', a', b') ↪ δ'[a'] × ⋯ × δ'[b']`, and compare
`N(σ, J(δ, a, b) ⊗ J(δ', a', b'), ·)` with the operator between the two big induced
representations. The latter factors as a product of rank-one normalized operators
`N(σ, δ[x] ⊗ δ'[x'], ·)` with `a ≤ x ≤ b`, `a' ≤ x' ≤ b'` (`x − a`, `x' − a'` integers).
"Si aucun de ces opérateurs n'a de pôle en s = 0, a fortiori N(σ, π, s) n'en a pas non
plus." Here, with `a = −k/2`, `b = k/2` and the twist moved into the parameter, the
rank-one operators are `N(σ, π, ·)` at `(c + x, c' + x')` with `x = k/2 − j` and
`x' = k'/2 − j'`, and these exponents run over the same lists `k/2, k/2 − 1, …, −k/2` and
`k'/2, …, −k'/2`.

## `SpehPairIrreducibilityCriterionStatement` (I.5 (ii), "⇐")

If `N(σ, J, ·)` is holomorphic at `s` and `N(σ, σJ, ·)` is holomorphic at `σs = (c', c)`,
then `I(J, s) = J[c] × J'[c']` is irreducible (`Representation.IsIrreducible` of the
representation of `GL_N(F)` on `induced _ _ J s`). In Lean the second operator has shape
`permutedShape _ σ`, blocks `permutedBlocks σ J` and point `permutedParameter σ s`.

MW, Lemma I.5 (ii) (printed p. 613), state: `J(δ, a, b) × J(δ', a', b')` is irreducible if
and only if the normalized operators `N(σ, π, s)` and `N(σ, σπ, σs)` are defined at
`s = (0, 0)`, for `π = J(δ, a, b) ⊗ J(δ', a', b')` and real segments `[a, b]`, `[a', b']`.
Only the implication "⇐" is stated here, at a complex point `s`. Write `c = Re c + iy` and
`c' = Re c' + iy'`. The representation `δ[iy]` is again irreducible, unitarizable and
square-integrable, and `J[c] = J(δ[iy], Re c − k/2, Re c + k/2)`; likewise for `J'[c']`.
The operators `N(σ, J, ·)` near `s` and `N(σ, J[c] ⊗ J'[c'], ·)` near `0` are the same family
after the shift of the parameter by `s`, and similarly for `σJ`. So the statement is MW's
implication applied to `δ[iy]`, `δ'[iy']` and the real segments
`[Re c − k/2, Re c + k/2]`, `[Re c' − k'/2, Re c' + k'/2]`.

## `UnlinkedSpehPairReductionStatement`

`DiscretePairPoleStatement` (MW I.4 (i), module `DiscretePairPoles`),
`SpehPairDominationHolomorphyStatement` (MW I.6.3 (i)), `SpehPairRankOneHolomorphyStatement`
and `SpehPairIrreducibilityCriterionStatement` together imply `UnlinkedSpehPairStatement`
(MW I.6.3 (ii), module `SpehPairHolomorphy`). All five are at the universe levels
`uF`, `uV`.

This is MW's proof of (ii) (printed pp. 622–624). With `(ρ, t)`, `(ρ', t')` the parameters
of `δ`, `δ'` and `a = Re c − k/2`, `b = Re c + k/2`, `a' = Re c' − k'/2`, `b' = Re c' + k'/2`
as in `SpehPairHolomorphy`, suppose the triples are not linked.

- *Holomorphy of `N(σ, J, ·)` at `s`.* If `b ≥ b' − |t − t'|` or `a ≥ a' − |t − t'|`, this
  is I.6.3 (i). Otherwise `b' > b + |t − t'|` and `a' > a + |t − t'|`. By the rank-one step
  it suffices that each `N(σ, δ ⊗ δ', ·)` is holomorphic at `(c + x, c' + x')`. If not, by
  I.4 (i) the pole condition `P` holds there: `ρ[i Im(c − c')] ≅ ρ'`,
  `Re c + x − Re c' − x' − (t + t') ∈ ℤ` and
  `−(1 + t + t') ≤ Re c + x − Re c' − x' < −|t − t'|`. The first is condition (1) of
  linkedness. Since `t − t'` and `t + t'` differ by the integer `2t'` and `x + k/2`,
  `x' + k'/2` are integers, the second gives (2) `a − a' − (t − t') ∈ ℤ`. As
  `x ≤ k/2` and `x' ≥ −k'/2`, the third gives `a' − b ≤ 1 + t + t'`, so (3)(ii) holds and
  the triples are linked, a contradiction. This is MW's case analysis with their
  condition (4), printed pp. 622–624.
- *Holomorphy of `N(σ, σJ, ·)` at `σs`.* MW: "par symétrie". Being linked is symmetric
  in the two triples ((3)(i) and (3)(ii) are exchanged), so the previous point applies to
  the exchanged data `(δ', δ, k', k)`, blocks `(J', J)` and point `(c', c)`. These are the
  blocks `permutedBlocks σ J` on `permutedShape _ σ` and the point `permutedParameter σ s`.
- *Irreducibility of `I(J, s)`.* MW: "l'assertion d'irréductibilité de (ii) résulte du
  lemme I.5 (ii)". This is `SpehPairIrreducibilityCriterionStatement` applied to the two
  previous points.
