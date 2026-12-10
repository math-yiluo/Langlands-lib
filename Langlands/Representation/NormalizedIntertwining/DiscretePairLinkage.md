# Linkage of the segments of two twisted square-integrable blocks

This module supplies the segment side of the proof of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22 (1989)),
§I.4, part (i), printed pp. 611–612. In that proof the location of the
poles of the normalized operator for two square-integrable blocks
`δ(ρ, m)`, `δ(ρ', m')` comes down to two facts: the induced
representation `I(π, s)` is irreducible exactly when the two twisted
segments are not linked (Zelevinsky, *Induced representations of reductive
p-adic groups II*, Ann. Sci. ÉNS 13 (1980), Theorem 9.7), and the
linkage of the two twisted segments is MW's arithmetic condition on
`s₀ = s_0 − s_1`. Both facts are stated and proved here.

## Contents

**Progressions of step one.** `realProgression α m` is the set
`{α, α + 1, …, α + m − 1}` of real numbers. `realProgression_linked_iff`
computes Zelevinsky's linkage for two such progressions whose midpoints
satisfy `α + (m − 1)/2 < β + (m' − 1)/2`: neither contains the other and
their union is again a progression exactly when `β − α ∈ ℤ`, `α < β`,
`α + m < β + m'` and `β ≤ α + m`.

**Segments on one line.** `cuspidalDatum_realTwist_injective` states that
the real twists `u ↦ ν^u c` of a cuspidal datum are pairwise distinct (by
the strict monotonicity of the scalar-uniformizer norm in
`Langlands.Representation.Classification.CuspidalScalarNorm`). Hence the
support of a segment beginning at `ν^α c` is the image of
`realProgression α m` (`segment_support_eq_image`), and
`segment_isLinked_iff_of_line` transfers the linkage criterion to two
segments beginning at `ν^α c` and `ν^β c`.

**Complex twists.** `complexPowerCharacter w` is the character
`a ↦ |a|^w` of `Fˣ`. `complexTwistSegment T w Δ` is the segment
`ν^w Δ`, obtained by twisting the base of `Δ` by `|det|^w`, and
`cuspidalComplexTwist T w c` is the cuspidal datum `ν^w c`. The module
proves that complex twists add, agree with real twists on real exponents
and are trivial at `0`; that twisting a segment head by `|det|^w` gives
a head of `ν^w Δ` (`isSegmentHead_complexTwistSegment`, from the
compatibility of segment constituents with character twists in
`Langlands.Representation.Classification.SegmentConstituentCharacterTwistCompatibilityProof`);
and that a complex twist of a class represented by `A` is represented by
the twist of `A` (`isRepresentedBy_cuspidalComplexTwist`).

**Real parts of twists between unitary classes.** For a class represented
by a unitarizable supercuspidal representation, the scalar-uniformizer
norm of `ν^w c` is `|det(ϖ · 1_r)|^(Re w)`, and `|det(ϖ · 1_r)| < 1`
(`scalarUniformizerNorm_cuspidalComplexTwist`,
`determinantNorm_scalar_uniformizer_lt_one`). Hence if `ν^w c = c'` for
two such classes, then `Re w = 0` (`re_eq_zero_of_cuspidalComplexTwist_eq`).
`cuspidalDatum_eq_iff_of_isRepresentedBy` states that two represented
classes are equal exactly when their ranks agree and their
representatives are isomorphic.

**Linkage of the two twisted segments.** Write `t = (m − 1)/2` and
`t' = (m' − 1)/2` for the lengths `m`, `m'` of `Δ`, `Δ'`, and
`d = ν^t b(Δ)`, `d' = ν^(t') b(Δ')` for the centres, represented by
unitarizable supercuspidal representations `ρ`, `ρ'`.

- `base_eq_twist_of_isLinked`: the beginnings of two linked segments lie
  on one line, `b(Δ₂) = ν^z b(Δ₁)` with `z ∈ ℤ`.
- `cuspidalComplexTwist_eq_of_isLinked`: if `ν^a Δ` and `ν^b Δ'` are
  linked, then `ν^(i Im(a − b)) d = d'`. The two beginnings lie on one
  line, so `ν^(v + a − b) d = d'` for a real `v`; the previous paragraph
  gives `Re(v + a − b) = 0`.
- `isLinked_complexTwistSegment_iff_of_eq`: once
  `ν^(i Im(a − b)) d = d'`, both segments lie on the line of
  `f = ν^(b + i Im(a − b)) d`, beginning at `ν^(x − t) f` and `ν^(−t') f`
  with `x = Re(a − b)`, and the criterion on one line applies.
- `linkage_arith_iff` rewrites the conditions on the line, for
  `m = 2t + 1` and `m' = 2t' + 1`, as `x − (t + t') ∈ ℤ` and
  `−(1 + t + t') ≤ x < −|t − t'|`.
- `isLinked_complexTwistSegment_iff` combines these: for `a − b = s₀` with
  `Re s₀ < 0`, the segments `ν^a Δ` and `ν^b Δ'` are linked exactly when
  `Δ'` and `Δ` have the same rank, `|det|^(i Im s₀) ⊗ ρ ≅ ρ'`,
  `Re s₀ − (t + t') ∈ ℤ` and `−(1 + t + t') ≤ Re s₀ < −|t − t'|`. This is
  the condition `P` of `DiscretePairPoleStatement`.

**Zelevinsky's criterion.** `induced_isIrreducible_iff_not_isLinked`: if
each block `π_i` is the irreducible head of a segment `Δ_i` of degree the
size of the block, then `I(π, s)` is irreducible exactly when no two of
the twisted segments `ν^(s_i) Δ_i` are linked. The proof forms the
segment product datum of the twisted segments with the twisted blocks,
whose heads are given by `isSegmentHead_complexTwistSegment`, identifies
its induced representation with `I(π, s)`, and applies
`Classification.segmentHeadProductIrreducibility`.
`induced_isIrreducible_iff_not_isLinked_pair` is the case of two
indices `k`, `l` exhausting the blocks, where only the pair `(k, l)`
needs to be checked (a segment is not linked to itself, and linkage is
symmetric).

**Irreducible targets.** `isIrreducible_of_surjective_of_isIrreducible_range`:
the target of a surjective intertwining map whose range is irreducible is
irreducible, since the inclusion of the range is then an isomorphism.
