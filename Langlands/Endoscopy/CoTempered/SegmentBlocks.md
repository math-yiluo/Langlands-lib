# Segment blocks and their conjugate duals

Module `Langlands.Endoscopy.CoTempered.SegmentBlocks`.

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix C.5, Proposition C.5.1 and Corollary C.5.2, as used in
§§7.4–7.6. The facts proved here are standard: the irreducible algebraic representation
`S_d = Sym^(d-1)` of `SL₂(ℂ)` is self-dual, and the dual of `τ |·|^(c/2) ⊠ S_d` is
`τ^∨ |·|^(-c/2) ⊠ S_d`.

## The mathematics

In Corollary C.5.2 the L-parameter of the standard module is the sum of the parameter of
the tempered part and, for each segment `s` of the Jacquet data, the pair of pieces
`τ |·|^(s.mid/2) ⊠ S_(s.len)` and its (conjugate) dual. The structure
`StarOrdinary` (module `Langlands.Endoscopy.CoTempered.StarPacketFamily`) records each
segment piece `M.segment s` only by an entry formula, `M.formula`: in the coordinates
`finProdFinEquiv : Fin h × Fin d ≃ Fin (h d)` its matrix at `(w, z)` has the entries

`|w|^(c/2) · ω(w)_(j,k) · Sym^(d-1)(z)_(r,t)`,

with `|w|^(1/2) = (artinNorm F E).half w`, `ω = M.weil s.ρ` and `Sym^(d-1)` given by
`GlobalGL.arthurEntry d`. The opposite piece is `reflect q (M.segment s)` (module
`Langlands.Endoscopy.CoTempered.StandardParameter`): the dual `dualL σ` when the lift `q`
is `none`, and the dual of the conjugate `dualL (l.conjugateL σ)` for a quadratic lift
`q = some l`. To compare a parameter with a sum of blocks, the Library uses the block
`blockEntry F E τ c d` (module `Langlands.Endoscopy.Parameter.BlockGamma`) for
`τ |·|^(c/2) ⊠ S_d`, and simultaneous conjugacy `SimConj` of matrix families (module
`Langlands.Endoscopy.Parameter.BlockConjugacy`). This module proves that

1. a segment piece is simultaneously conjugate to the block `τ |·|^(c/2) ⊠ S_d` for
   every `τ` whose restriction to the Weil group is simultaneously conjugate to `ω`;
2. if moreover `τ` is conjugate self-dual (`IsConjugateSelfDual`, module
   `Langlands.Endoscopy.Parameter.ConjugateDuality`) for the conjugation data of the lift,
   the opposite piece is simultaneously conjugate to the block `τ |·|^(-c/2) ⊠ S_d`.

The second statement needs the self-duality of `S_d`. With the monomial basis used by
`arthurEntry`, write `M(g)` for the matrix of `Sym^(d-1)(g)` and `W` for the diagonal
matrix of the binomial coefficients `binom(d-1, i)`. Then `M(gᵀ) W = W M(g)ᵀ` for every
`g ∈ SL₂(ℂ)`: for the unipotent matrices `u(s) = [[1, s], [0, 1]]` and
`ℓ(s) = [[1, 0], [s, 1]]` this is the identity
`binom(d-1, i) binom(i, j) = binom(d-1, j) binom(d-1-j, i-j)` between the explicit
entries, the relation is stable under products, and every element of `SL₂(ℂ)` is a product
of such matrices. Since `(a⁻¹)ᵀ = w a w⁻¹` for the Weyl element `w = [[0, -1], [1, 0]]`
(`arthurWeyl`), the relation for `a⁻¹` gives `P M(a⁻¹)ᵀ = M(a) P` with
`P = M(w⁻¹) W`.

## Results

Namespace `Langlands.Endoscopy.Parameter`:

- `SimConj.comp`, `SimConj.smul`, `SimConj.transpose`, `SimConj.kronecker`: simultaneous
  conjugacy of two families is preserved by precomposition with a map of index sets,
  by multiplication of both families with the same scalar function, by transposition, and
  by Kronecker products of two simultaneously conjugate pairs.
- `GlobalGL.arthurEntry_mul`, `GlobalGL.arthurEntry_one_eq`: the matrices
  `Matrix.of (arthurEntry n g)` are multiplicative in `g` and equal `1` at `g = 1`.
- `GlobalGL.arthurBinomial n`: the diagonal matrix of the binomial coefficients
  `binom(n-1, i)`; `GlobalGL.arthurBinomialUnits n` is the same matrix as a unit.
- `GlobalGL.arthurEntry_dual_simConj n`: the contragredient family
  `a ↦ (Matrix.of (arthurEntry n a⁻¹))ᵀ` is simultaneously conjugate to
  `a ↦ Matrix.of (arthurEntry n a)`, with conjugating matrix
  `arthurHom n arthurWeyl⁻¹ * arthurBinomialUnits n`.

Namespace `Langlands.Endoscopy.CoTempered`, for a `p`-adic field `F` and an extension `E`:

- `simConj_blockEntry_of_formula hσ hτ`: if the piece `σ` of degree `h d` satisfies the
  entry formula above with exponent `c` and Weil factor `ω` (hypothesis `hσ`), and `ω` is
  simultaneously conjugate to `w ↦ τ(w, 1)` (hypothesis `hτ`), then
  `SimConj (pieceValue ⟨_, σ⟩) (blockEntry F E τ c d)`.
- `simConj_reflect_blockEntry_of_formula_none hσ hτ hself`: under the same hypotheses, if
  `τ` is conjugate self-dual for `ConjugationData.untwisted` (that is, self-dual), then
  `SimConj (pieceValue ⟨_, reflect none σ⟩) (blockEntry F E τ (-c) d)`.
- `simConj_reflect_blockEntry_of_formula_some l hσ hτ hself`: the same for a quadratic
  lift `l : QuadraticWeilLift F E`, with `τ` conjugate self-dual for `l.lData`, and the
  conclusion for `reflect (some l) σ`.
- `simConj_reflect_blockEntry_of_formula q hσ hτ hself`: both cases at once, with the
  conjugation data written as a `match` on `q`. A hypothesis stated with an inline `match`
  of another declaration is not definitionally recognised as this one by the elaborator;
  callers in that situation do `cases` on the lift and use the `_none` or `_some` form.
- `StarOrdinary.segment_simConj M hs hτ`: for `M : StarOrdinary T H` and a segment
  `s ∈ H.m₀`, the piece `M.segment s` is simultaneously conjugate to
  `blockEntry D.factors.F D.factors.E τ s.mid s.len`, for every `τ` whose restriction to
  the Weil group is simultaneously conjugate to `M.weil s.ρ`.
- `StarOrdinary.segment_reflect_simConj M hs hτ hself`: under the same hypotheses, if `τ` is
  conjugate self-dual for the conjugation data of `D.factors.lift`, the opposite piece
  `reflect D.factors.lift (M.segment s)` is simultaneously conjugate to
  `blockEntry D.factors.F D.factors.E τ (-s.mid) s.len`.

## Proofs

- The four `SimConj` operations transport the conjugating unit and the index equivalence:
  unchanged for `comp` and `smul`, the transpose of the inverse for `transpose`, and the
  Kronecker product of the units with the product equivalence for `kronecker` (using
  `mul_kronecker_mul` and `kroneckerMap_reindex`).
- Self-duality of `Sym^(n-1)`. A private predicate `Rule n g` is the relation
  `M(gᵀ) W = W M(g)ᵀ`. It is stable under products because `(g h)ᵀ = hᵀ gᵀ`. For `u(s)` the
  entries are `M(u(s))_(j,i) = s^(i-j) binom(i, j)` and for `ℓ(s)` they are
  `M(ℓ(s))_(i,j) = s^(i-j) binom(n-1-j, i-j)` for `j ≤ i` and `0` otherwise (coefficients of
  powers of `X + s` and `1 + s X` respectively); `Rule n (u(s))` is then `Nat.choose_mul`, and
  `Rule n (ℓ(s))` follows by transposing it. If `g₁₀ ≠ 0` then
  `g = u((g₀₀ - 1)/g₁₀) ℓ(g₁₀) u((g₁₁ - 1)/g₁₀)`; otherwise `g = ℓ(1) (ℓ(-1) g)` and
  `ℓ(-1) g` has a nonzero lower-left entry. Hence `Rule n g` holds for all `g`.
  Applying it to `a⁻¹` and using `(a⁻¹)ᵀ = w a w⁻¹` (checked on `2 × 2` matrices with the
  adjugate) gives `arthurEntry_dual_simConj`.
- `simConj_blockEntry_of_formula`: the Kronecker product of `hτ` (precomposed with the
  projection to the Weil factor) and the trivial conjugacy of `Sym^(d-1)`, multiplied by
  the scalar `|w|^(c/2)`, is reindexed along `finProdFinEquiv` and compared entrywise with
  `hσ` and the definition of `blockEntry`.
- The reflected statements go through one private lemma for a piece `ρ` with
  `ρ(w, z) = (σ(a w, z)⁻¹)ᵀ`, where `a` is the identity or `l.action` and
  `|a w| = |w|` (`l.artinNorm_action`). The Weil factor `w ↦ ω((a w)⁻¹)ᵀ` is
  simultaneously conjugate to `τ(·, 1)` by `hτ`, `SimConj.transpose` and the conjugate
  self-duality of `τ` restricted to `(w, 1)`; the `SL₂` factor by
  `arthurEntry_dual_simConj`; the scalar becomes `|w|^(-c/2)`. The two lifts then differ
  only in the choice of `a`. `StarOrdinary.segment_reflect_simConj` generalizes
  `D.factors.lift` and splits into these two cases.
