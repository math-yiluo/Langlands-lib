# At most a simple pole for a Speh block and a square-integrable block, from §I.4

This module proves that `SpehDiscretePairSimplePoleStatement` (module `SpehDiscretePairInputs`)
follows from `DiscretePairPoleStatement` (module `DiscretePairPoles`). The source is
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989): the proof of
§I.6.2 (i), printed pp. 619–620, steps (1)–(4), which reduces the operator of a Speh block and a
square-integrable block to the operator of two square-integrable blocks (§I.4, Lemma (i),
printed p. 611) and to the induction hypothesis. The main theorem is

`spehDiscretePairSimplePole_of_discretePairPole :
  DiscretePairPoleStatement → SpehDiscretePairSimplePoleStatement`.

The module does not prove `DiscretePairPoleStatement`; it is a hypothesis of the main theorem.

Throughout, `q` is the residue cardinality of `F` and `spectralPoint q x = q^(-x)`, so that
`1 - spectralPoint q ((t_0 - t_1) - z)` is the function `t ↦ 1 - q^(z - (t_0 - t_1))`, which
vanishes to first order along the hyperplane `t_0 - t_1 = z`.

## The polar factor (section `Polar`)

- `polarRegular T i j z` is the regular function
  `1 - q^z · X_{ij}` on `ℂ^ι`, where `X_{ij} = evalRegular T (pairUniformizer T i j)` is the
  regular function `t ↦ q^(-(t_i - t_j))`.
- `regularEval_polarRegular`: its value at `t` is `1 - spectralPoint q ((t_i - t_j) - z)`. The
  proof evaluates through the ring morphism `regularEvalHom` and combines the two spectral
  points with `spectralPoint_add`.
- `analyticOnNhd_polarFactor`: this function is entire, being the evaluation of a regular
  function (`analyticOnNhd_regularEval`).

## Scaled holomorphy for two square-integrable blocks (section `Pair`)

The predicate `IsScaledHolomorphicAt F ψ ν σ π g s` (module `ScaledNormalizedHolomorphy`) says
that `g · N(σ, π, ·)` has a presentation regular at `s`.

- `IsNormalizedHolomorphicAt.isScaledHolomorphicAt_polar`: if `N(σ, π, ·)` is holomorphic at `s`,
  then `t ↦ (1 - spectralPoint q ((t_i - t_j) - z)) N(σ, π, t)` has a presentation regular at `s`.
  This is `IsNormalizedHolomorphicAt.isScaledHolomorphicAt_regular` for the regular function
  `polarRegular`, followed by `IsScaledHolomorphicAt.congr_fun` and `regularEval_polarRegular`.
- `isScaledHolomorphicAt_of_discretePairPole`: MW §I.4, Lemma (i), in the form needed below.
  Assume `DiscretePairPoleStatement`. Let `π` be a pair of irreducible unitarizable
  square-integrable blocks of ranks `n`, `n'`, with segments `Δ`, `Δ'`, supercuspidal
  representations `ρ`, `ρ'` and head conditions exactly as in that statement. Then for every
  `s ∈ ℂ²` the family `t ↦ (1 - spectralPoint q ((t_0 - t_1) - (s_0 - s_1))) N((0 1), π, t)` has a
  presentation regular at `s`. Proof: apply the statement at `s`. If `N((0 1), π, ·)` is
  holomorphic at `s`, use the previous lemma with `z = s_0 - s_1`. Otherwise the first half of
  the statement shows that its condition `P(s)` holds, and its second half gives the required
  presentation.

## Speh blocks of length one (section `SpehZero`)

A Speh block of length one of `δ` (`IsSpehBlock F ψ ν hn δ 0 V`, a representation of
`GL_{(0 + 1) n}`) is `δ` itself up to the identification of ranks. The module draws two
consequences from the length-one Speh facts of the classification (`isSpeh_of_isSpehBlock`,
`blockProperties_lengthOneSpeh`, `spehLengthOneComparison`):

- `blockProperties_of_isSpehBlock_zero`: if `δ` is irreducible, unitarizable and
  square-integrable, so is `V`.
- `isSegmentHead_cast_of_iso`: if `h : m = n`, `V` is a representation of `GL_m`, `δ` one of
  `GL_n`, `h ▸ V ≅ δ`, and `δ` is the head of the segment `Δ`, then `V` is the head of `Δ` (for
  the matching casts along the degree of `Δ`). Proof by substituting the equalities of ranks and
  `IsSegmentHead.of_equiv`.
- `isSegmentHead_of_isSpehBlock_zero`: if `δ` is the head of `Δ`, so is `V`. The comparison
  `spehLengthOneComparison` provides the isomorphism `V ≅ δ` (after the cast along
  `(0 + 1) n = n`), and `isSegmentHead_cast_of_iso` concludes.

These let the length-one Speh block `J'` of `δ'`, and the length-one first factor in the
splitting below, be fed into `DiscretePairPoleStatement`.

## Moving the point condition (section `Point`)

`IsSpehDiscretePairPoint F Δ Δ' ρ ρ' k s` (module `SpehDiscretePairInputs`) is the condition
`ρ ⊗ |det|^(i Im(s_0 - s_1)) ≅ ρ'` and `Re s_0 + k/2 + |t - t'| = Re s_1`.
`IsSpehDiscretePairPoint.shift` says that it holds for `(k', w)` once it holds for `(k, s)` and
`Im(w_0 - w_1) = Im(s_0 - s_1)`, `Re w_0 + k'/2 = Re s_0 + k/2` and `Re w_1 = Re s_1`: the first
condition depends on `w` only through `Im(w_0 - w_1)`, and the second is linear arithmetic.

## The reduction (section `Reduction`)

`spehDiscretePairSimplePole_of_discretePairPole`. Let `J` be a Speh block of `(δ, k)` and `J'`
one of `(δ', 0)`, with the hypotheses of `SpehDiscretePairSimplePoleStatement`, the induction
hypothesis `SpehDiscretePairHolomorphicBelow … k`, and a point `s` with
`IsSpehDiscretePairPoint … k s`. The goal is that
`t ↦ (1 - spectralPoint q ((t_0 - t_1) - (s_0 - s_1))) N((0 1), (J, J'), t)` has a presentation
regular at `s`. First, `J'` is irreducible, unitarizable and square-integrable and is the head
of `Δ'` (section `SpehZero`). Then, by cases on `k`:

- `k = 0`. The same holds for `J` and `Δ`, and `isScaledHolomorphicAt_of_discretePairPole`
  applied to `(J, J')` is the goal. The point condition is not needed here.
- `k = k' + 1`, `n = n₀ + 1`. This is MW's splitting of the first segment. Write
  `J = J(δ, a, b)` for the Speh block of length `k' + 2`.
  `exists_spehBlock_split_embedding` (with `k₁ = 0`, `k₂ = k'`) embeds `J`, viewed as a
  representation `V'` of `GL_{(0 + 1) n + (k' + 1) n}`, into the representation induced from
  `(ρ_0, ρ_1)` twisted by `x = (-(k' + 1)/2, 1/2)`, where `ρ_0 = δ[a]` is a Speh block of `(δ, 0)`
  and `ρ_1 = J(δ, a + 1, b)` one of `(δ, k')`. `isPairFactorSplitting_spehLeft` gives the matching
  splitting of the pair factors of `(J, J')` into those of `(ρ_0, J')` at `z - (k' + 1)/2` and
  those of `(ρ_1, J')` at `z + 1/2`. Then:
  - the factor `(ρ_0, J')` at `w = (s_0 - (k' + 1)/2, s_1)`: `ρ_0` is square-integrable and the
    head of `Δ` (section `SpehZero`), so `isScaledHolomorphicAt_of_discretePairPole` gives a
    presentation of `t ↦ (1 - spectralPoint q ((t_0 - t_1) - (w_0 - w_1))) N((0 1), (ρ_0, J'), t)`
    regular at `w`;
  - the factor `(ρ_1, J')` at `(s_0 + 1/2, s_1)`: by `IsSpehDiscretePairPoint.shift` this point
    satisfies the condition for `k'`, since `Re(s_0 + 1/2) + k'/2 = Re s_0 + (k' + 1)/2`, so the
    induction hypothesis at `k' < k' + 1` makes `N((0 1), (ρ_1, J'), ·)` holomorphic there;
  - `isScaledHolomorphicAt_of_firstBlockEmbedding` (module `ScaledNormalizedHolomorphy`), with
    the entire scalar factor of `analyticOnNhd_polarFactor`, combines the two into a
    presentation regular at `s` of
    `t ↦ (1 - spectralPoint q (((t_0 - (k' + 1)/2) - t_1) - (w_0 - w_1))) N((0 1), (V', J'), t)`.
    The scalar factor equals `1 - spectralPoint q ((t_0 - t_1) - (s_0 - s_1))`
    (`IsScaledHolomorphicAt.congr_fun` and `ring`), and `isScaledHolomorphicAt_congr` transports
    the result from `(V', J')` back to `(J, J')` along the heterogeneous equalities of the
    shapes and blocks (`twoBlocks_heq`, `pairBlocks_heq`).

The route differs from MW's text in the choice of splitting: MW's diagram splits `J` and
regroups four blocks, while here `J(δ, a, b) ⊂ δ[a] × J(δ, a + 1, b)` is split once at its first
segment, so that the induction hypothesis applies to `(J(δ, a + 1, b), J')` and §I.4 applies to
`(δ[a], J')` directly; the possible pole comes only from the factor of the operator that
exchanges `δ[a]` and `J'`.
