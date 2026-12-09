# Steps of the proof of MW §I.6.3 (i): splitting, the discrete-pair lemma and duality

Module `Langlands.Representation.NormalizedIntertwining.SpehPairDominationInputs`. It
defines the predicate `IsSpehBlock` and states four propositions used by Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989)
(`moeglin-waldspurger-1989-residual-spectrum`; PDF page = printed page − 603), in their proof
of Lemma I.6.3 (i) (printed pp. 622–624). The setting is a \(p\)-adic field. The file states
these propositions and contains no proof.

Let `F` be a \(p\)-adic field with its canonical topology, `ψ` a unitary additive character of
`F` and `ν` a Haar measure on `F` self-dual for `ψ`. All representations are smooth and
complex, with values in `SmoothRep.{0, uF, max uF uV}`. Write `π[x]` for the twist of `π` by
`|det|^x` and `×` for normalized parabolic induction. In each statement `δ` and `δ'` are
irreducible (`Representation.IsIrreducible`), unitarizable (`IsUnitarizable`) and
square-integrable (`IsSquareIntegrable`) representations of `GL_n(F)` and `GL_{n'}(F)`,
`n, n' > 0`.

## `IsSpehBlock`

`IsSpehBlock F ψ ν hn δ k V` says that the representation `V` of `GL_{(k+1)n}(F)` is
isomorphic (`Representation.Equiv`) to the range of some value `A` (`IsNormalizedValue`) of
the normalized intertwining operator `N(w, δ[k/2] ⊗ δ[k/2 − 1] ⊗ ⋯ ⊗ δ[−k/2], 0)`, where `w`
is `Fin.revPerm` on `BlockShape.uniform (k + 1) n` and the exponents are `j ↦ k/2 − j`. This
is word for word the hypothesis on each block in `SpehPairDominationHolomorphyStatement`
(module `SpehPairHolomorphy`). In MW's notation (§I.5, printed p. 612; MW's segments have real
ends) `V` is the Speh block `J(δ, −k/2, k/2)`. For real `x` its twist `V[x]` is
`J(δ, x − k/2, x + k/2)`; for complex `c` it is `J(δ[i Im c], Re c − k/2, Re c + k/2)`, where
`δ[i Im c]` is again irreducible, unitarizable and square-integrable. For `k = 0` there is one
block and `w` is the identity: MW's `J(δ, 0, 0)` is `δ`.

## Common data and notation

For `k, k' ∈ ℕ`, a *pair of Speh blocks for `(δ, k)` and `(δ', k')`* is a family `J` of
`Blocks` on the shape `Shahidi.twoBlocks ((k + 1)n) ((k' + 1)n')` with
`IsSpehBlock … δ k (J 0)` and `IsSpehBlock … δ' k' (J 1)`; write `J' = J 1`. Then `σ` is the
transposition `Equiv.swap 0 1`, `s = (c, c') ∈ ℂ²`, and `N(σ, (J, J'), ·)` is the normalized
intertwining operator on `J[c] × J'[c']`; holomorphy at a point is
`IsNormalizedHolomorphicAt` (module `Normalized`). Following MW (§I.6.3) write, with the
unitary twists `δ_c = δ[i Im c]` and `δ'_{c'} = δ'[i Im c']`,

- `a = Re c − k/2`, `b = Re c + k/2`, so that `J[c] = J(δ_c, a, b)`;
- `a' = Re c' − k'/2`, `b' = Re c' + k'/2`, so that `J'[c'] = J(δ'_{c'}, a', b')`.

All ends are real, as in MW.

## `SpehBlockLeftSplitStatement` (MW p. 623)

Let `k = k₁ + k₂ + 1` and let `J` be a pair of Speh blocks for `(δ, k)` and `(δ', k')`. Then
there are pairs of Speh blocks `J₁` for `(δ, k₁)`, `(δ', k')` and `J₂` for `(δ, k₂)`,
`(δ', k')` with the same second block (`J₁ 1 = J 1`, `J₂ 1 = J 1`) such that for every `s`:
if `N(σ, J₁, ·)` is holomorphic at `(c − (k₂ + 1)/2, c')` and `N(σ, J₂, ·)` is holomorphic at
`(c + (k₁ + 1)/2, c')`, then `N(σ, J, ·)` is holomorphic at `s`.

At these points the first blocks are `J₁ 0 [c − (k₂ + 1)/2] = J(δ_c, a, a + k₁)` and
`J₂ 0 [c + (k₁ + 1)/2] = J(δ_c, a + k₁ + 1, b)`, with the real ends `a`, `b` and the unitary
twist `δ_c` of the notation above (the imaginary part of `c` is unchanged by the shifts). With
`c₀ = a + k₁` this is the inclusion `J(δ_c, a, b) ⊂ J(δ_c, a, c₀) × J(δ_c, c₀ + 1, b)`.

MW (printed p. 623) use this inclusion when the second block is a single `δ'[b']` (`a' = b'`),
with the cut `c₀ = b' − |t − t'|`. They put `π'' = J(δ, a, c₀) ⊗ J(δ, c₀ + 1, b) ⊗ δ'[b']`
and compare `N(σ, π, s)` with the operator `N(σ_{1,2}, σ_{2,3}π'', σ_{2,3}s'') ∘ N(σ_{2,3}, π'', s'')`
on the three-block induced representation (commutative diagram on p. 623; the transpositions
`σ_{1,2}`, `σ_{2,3}` of three blocks are defined in §I.6.1, printed p. 617), so `N(σ, π, ·)` is holomorphic where the two operators for the pieces are. The statement
allows any second Speh block and any cut; the argument is the same embedding into the
three-block induced representation, restriction of the operator, and the cocycle relation MW
§I.1 (1) (printed p. 607). The normalizing factors match because the factors of a Speh block
are the products over its square-integrable constituents (MW §I.2 (5), printed p. 609). The
statement is existential in `J₁`, `J₂`: any blocks with the stated Speh property and the same
second block may be used.

## `SpehBlockRightSplitStatement` (MW p. 623)

Let `J` be a pair of Speh blocks for `(δ, k)` and `(δ', k' + 1)`. Then there are pairs of
Speh blocks `J₁` for `(δ, k)`, `(δ', 0)` and `J₂` for `(δ, k)`, `(δ', k')` with the same first
block (`J₁ 0 = J 0`, `J₂ 0 = J 0`) such that for every `s`: if `N(σ, J₁, ·)` is holomorphic at
`(c, c' − (k' + 1)/2)` and `N(σ, J₂, ·)` is holomorphic at `(c, c' + 1/2)`, then
`N(σ, J, ·)` is holomorphic at `s`.

Here the second block is for `(δ', k' + 1)`, so `a' = Re c' − (k' + 1)/2`,
`b' = Re c' + (k' + 1)/2` and `J'[c'] = J(δ'_{c'}, a', b')`. At the two points the second
blocks are `J₁ 1 [c' − (k' + 1)/2] = δ'_{c'}[a'] = δ'[a' + i Im c']` and
`J₂ 1 [c' + 1/2] = J(δ'_{c'}, a' + 1, b')`. This is the inclusion
`J(δ', a', b') ⊂ δ'[a'] × J(δ', a' + 1, b')` of MW p. 623 (for `δ'_{c'}`), which splits off the
first segment of the second block. MW put `π'' = J(δ, a, b) ⊗ δ'[a'] ⊗ J(δ', a' + 1, b')` and
reduce to `N(σ_{2,3}, σ_{1,2}π'', σ_{1,2}s'') ∘ N(σ_{1,2}, π'', s'')`, whose factors are the
operators for the two pairs. Only this split of the second block is stated; it is the only
one MW's proof uses.

## `SpehDiscretePairHolomorphyStatement` (MW §I.6.2, Lemma (i), p. 618)

Besides `δ`, `δ'` the statement takes their parameters, in the form used by
`SpehPairDominationHolomorphyStatement`: segments `Δ`, `Δ'` of degrees `n`, `n'`, unitarizable
supercuspidal representations `ρ`, `ρ'` representing the bases of `Δ`, `Δ'` twisted by
`(length − 1)/2` (that is, the centred segments `[ρ[−t], ρ[t]]`, `[ρ'[−t'], ρ'[t']]`), and
`IsSegmentHead Δ δ`, `IsSegmentHead Δ' δ'`. Here `t = (length Δ − 1)/2` and
`t' = (length Δ' − 1)/2`.

Let `J` be a pair of Speh blocks for `(δ, k)` and `(δ', 0)`, and `s = (c, c')`. Put
`y = Im(c − c')`. Assume

- `Δ'` and `Δ` have the same rank and `ρ ⊗ |det|^{iy} ≅ ρ'`. This is the cuspidal match used
  by `DiscretePairPoleStatement`: MW print condition (a) of §I.4 (printed p. 611) as
  `ρ ≃ ρ'[Im(s₀)]`, and the intended, sign-corrected condition, explained in the Markdown of
  the module `DiscretePairPoles` (remark on condition (a)), is `ρ ≃ ρ'[−iy]` with `y = Im(s₀)`;
- `Re c + k/2 + |t − t'| = Re c'`, that is `b' = b + |t − t'|` (here `a' = b' = Re c'`).

Then `N(σ, J, ·)` is holomorphic at `s`.

MW §I.6.2 keep the notation of §I.6.1, where `δ` and `δ'` are attached to the same
supercuspidal `ρ` and the segments `[−t, t]`, `[−t', t']`, fix `a ∈ ℕ`, and state: for
`π = J(δ, −a, 0) ⊗ δ'[|t − t'|]`, the operator `N(σ, π, s)` is holomorphic at `s = 0`
(Lemma (i)). The statement above is this lemma with `a = k`, after twisting both blocks by
`|det|^{c + k/2}` and the second block by the unitary character `|det|^{−iy}`: then
`J 0 [c] = J(δ, −k, 0)[c + k/2]` and `δ'[c'] = (δ' ⊗ |det|^{−iy})[|t − t'|][c + k/2]`, and
`δ' ⊗ |det|^{−iy}` is attached to `ρ' ⊗ |det|^{−iy} ≅ ρ` and the same `t'`.

## `SpehPairAdjointHolomorphyStatement` (compact Hermitian form of MW §I.1 (4))

Let `J` be a pair of Speh blocks for `(δ, k)` and `(δ', k')` and let `J'` be the swapped pair
on `Shahidi.twoBlocks ((k' + 1)n') ((k + 1)n)`, with `J' 0 = J 1` and `J' 1 = J 0`. For every
`s = (c, c')`, if `N(σ, J', ·)` is holomorphic at `(−c̄', −c̄)`, then `N(σ, J, ·)` is
holomorphic at `s`. Only this implication is stated.

*MW's duality.* MW §I.1 (4) (printed p. 607) express the adjoint of `N(σ, π, s)` by the operator
for `σπ̌` at the reflected parameter, where `π̌` is the smooth contragredient (defined in §I.1,
p. 607). On p. 624 they apply it to `π = J(δ, a, b) ⊗ J(δ', a', b')`: holomorphy of `N(σ, π, ·)`
at `0` in the case `b ≥ b' − |t − t'|` gives holomorphy of `N(σ, σπ̌, ·)` at `0`, where
`σπ̌ = J(δ̌', −b', −a') ⊗ J(δ̌, −b, −a)`, and a change of variables gives the case
`a ≥ a' − |t − t'|`.

*The Lean form.* The statement keeps the original representations `J 1`, `J 0` in the swapped
pair and conjugates the parameter: it is the compact Hermitian version of the duality, not
MW's contragredient version. It rests on three facts, which this file does not prove: the
centred Speh blocks `J(δ, −k/2, k/2)` are unitary (MW §I.5 (1), printed p. 612); for invariant
inner products on the blocks, values of `N(σ, J, ·)` at `s` and of `N(σ, (J 1, J 0), ·)` at
`(−c̄', −c̄)` are adjoint for the compact pairing of the induced representations
(`AdjointStatement`, module `Adjoint`, proved as `adjoint` in module `AdjointProof`); and this
identity of meromorphic families, valid on their common regular locus, transfers holomorphy
from the reflected conjugate parameter `(−c̄', −c̄)` to `s`. For a unitary but not self-dual
block the two versions differ: a unitary character `χ` of `GL_1(F)` with `χ² ≠ 1` has
contragredient `χ⁻¹ ≠ χ`.
