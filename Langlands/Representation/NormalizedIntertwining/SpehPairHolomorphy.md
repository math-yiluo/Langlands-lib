# Holomorphy of the normalized operator for two Speh blocks

Module `Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphy`. It states
Lemma I.6.3 (i) and (ii) of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS (4) 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`, printed p. 622; PDF page =
printed page − 603), for a \(p\)-adic field. The file states the lemma and contains no proof.

Let `F` be a \(p\)-adic field with its canonical topology, `ψ` a unitary additive character
of `F` and `ν` a Haar measure on `F` self-dual for `ψ`. All representations are smooth and
complex, with values in `SmoothRep.{0, uF, max uF uV}`. Write `π[x]` for the twist of `π`
by `|det|^x` and `×` for normalized parabolic induction.

## Data common to both statements

- `δ` and `δ'` are irreducible unitarizable square-integrable representations of `GL_n(F)`
  and `GL_{n'}(F)`, `n, n' > 0`.
- `(ρ, t)` and `(ρ', t')` are their parameters in the sense of MW §I.3. They are given
  exactly as in `DiscretePairPoleStatement` (module `DiscretePairPoles`): a segment `Δ` of
  degree `n` with `δ` its irreducible head (`IsSegmentHead`), `t = (Δ.length − 1)/2`, and a
  unitarizable supercuspidal `ρ` representing the midpoint of `Δ`. The same holds for `δ'`.
  These are the fields of `Classification.SquareIntegrableSegmentParameter`.
- *Speh blocks.* For `k ∈ ℕ`, `J` is a representation of `GL_{(k+1)n}(F)` isomorphic
  (`Representation.Equiv`) to the range of some value `A` of the normalized operator
  `N(w, δ[k/2] ⊗ δ[k/2 − 1] ⊗ ⋯ ⊗ δ[−k/2], 0)`. Here `w` is `Fin.revPerm` on the shape
  `BlockShape.uniform (k + 1) n`, the exponents are `j ↦ k/2 − j`, and "value" is
  `IsNormalizedValue`. This is word for word the hypothesis on `J i` in
  `SquareIntegrableSegmentDiagramStatement` (module `GenericSegmentInputs`). In MW's notation
  (§I.5, printed p. 612) the range is `J(δ, −k/2, k/2)`, and `J[c] = J(δ, c − k/2, c + k/2)`.
  Likewise `J'` is a Speh block of `(δ', k')`.
- `Π = (J, J')` are blocks on `Shahidi.twoBlocks ((k + 1)n) ((k' + 1)n')`, `σ` is the
  transposition `Equiv.swap 0 1`, and `s = (c, c') ∈ ℂ²`. The induced representation
  `I(Π, s)` (`induced`) is `J[c] × J'[c']`.
- `a = Re c − k/2`, `b = Re c + k/2`, `a' = Re c' − k'/2`, `b' = Re c' + k'/2`.

`N(σ, Π, ·)` is the normalized intertwining operator, and holomorphy at a point is
`IsNormalizedHolomorphicAt` (module `Normalized`).

## `SpehPairDominationHolomorphyStatement` (I.6.3 (i))

If `b ≥ b' − |t − t'|` or `a ≥ a' − |t − t'|`, then `N(σ, Π, ·)` is holomorphic at `s`.

## `UnlinkedSpehPairStatement` (I.6.3 (ii))

The triples are *linked* when (1), (2) and one of (3)(i), (3)(ii) hold:

- (1) `ρ ⊗ |det|^{i Im(c − c')} ≅ ρ'`. In Lean, the ranks of the two segments agree, and
  `SmoothRep.twist` of `ρ` by `determinantComplexPower (i Im(c − c'))` is isomorphic to `ρ'`.
- (2) `a − a' − (t − t') ∈ ℤ`.
- (3)(i) `b > b' + |t − t'|`, `a > a' + |t − t'|` and `a − b' ≤ 1 + t + t'`.
- (3)(ii) `b' > b + |t − t'|`, `a' > a + |t − t'|` and `a' − b ≤ 1 + t + t'`.

If the triples are not linked, then three conclusions hold:

- `I(Π, s) = J[c] × J'[c']` is irreducible, stated as `Representation.IsIrreducible` of the
  representation of `GL_N(F)` on `induced _ _ Π s`, the source space of `N(σ, Π, s)`.
- `N(σ, Π, ·)` is holomorphic at `s`.
- `N(σ, σΠ, ·)` is holomorphic at `σs = (c', c)`. In Lean the shape is
  `permutedShape _ σ`, the blocks `permutedBlocks σ Π` and the point
  `permutedParameter σ s`.

MW write "π est irréductible" for `π = J(δ, a, b) ⊗ J(δ', a', b')`. The tensor product of
two irreducible representations is irreducible, so the content of the assertion is the
irreducibility of the induced representation `J(δ, a, b) × J(δ', a', b')`, which is what
is stated here.

## Relation to MW's formulation

MW state the lemma at `s = 0`, for `J(δ, a, b) ⊗ J(δ', a', b')` with real `a, b, a', b'`
such that `[a, b]`, `[a', b']` are segments. Their condition (1) is `ρ ≃ ρ'`. The form here,
at complex centres `c, c'`, is the same lemma after unitary twists. Write `c = Re c + iy`,
`c' = Re c' + iy'`, and `χ = |det|^{iy}`.

First, a common shift of both coordinates of `s` by `iy` twists `J[c] × J'[c']` by the
unitary character `χ` of `GL_N(F)`. It changes neither irreducibility nor the holomorphy of
the operators. The pair becomes `J[Re c]`, `J'[c' − iy]`, with `c' − iy = Re c' + i(y' − y)`.

Then `δ'[i(y' − y)]` is again irreducible, unitarizable and square-integrable, with
parameter `(ρ'[i(y' − y)], t')`. Its Speh block is `J'[i(y' − y)]`. So the second block is
`J(δ'[i(y' − y)], a', b')`. MW's condition (1) for `ρ` and `ρ'[i(y' − y)]` reads
`ρ ≅ ρ'[i(y' − y)]`, that is, `ρ[i Im(c − c')] ≅ ρ'`. This is condition (1) above.
Conditions (2), (3) and the hypothesis of (i) involve only the real parts `a, b, a', b'`
and are unchanged. MW's domination notation `[a, b] ≥ [a', b']`, defined in the same
paragraph, does not enter the lemma and is not stated.
