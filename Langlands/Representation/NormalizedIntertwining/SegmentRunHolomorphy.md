# Restricted presentations regular at a point of an affine parameter family

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunHolomorphy`.

For an affine map `θ : ℂ^κ → ℂ^{B.length}` of parameters (`κ` finite) with integral linear
part, a normalized operator `N(σ, π, ·)` of irreducible unitarizable square-integrable blocks
whose inversion gaps at `θ t₀` have real parts `> −1` has a restricted presentation along `θ`
regular at `t₀`. Under hypothesis (a) of the range
statement this applies to every permutation of the datum `w₁ (δ, λ(t))`.

## Declarations

- `exists_restricted_of_neg_one_lt`: `normalizedHolomorphic_of_neg_one_lt` (module
  `SquareIntegrableHolomorphy`, with the cocycle relation and tempered holomorphy) gives a full
  presentation regular at `θ t₀`; its affine restriction (`RationalFamily.affineRestrict`) is a
  restricted presentation regular at `t₀`.
- `segLineCoeff`, `segLineConst`, `segLine_affine`: the parameter of the segment datum permuted
  by `w₁` is affine in the segment parameters with integral coefficients.
- `exists_segLine_restricted`: under hypothesis (a) at `t₀` for `w₁`, every normalized operator
  `N(x, w₁ δ, ·)` has a restricted presentation along `t ↦ w₁ λ(t)` regular at `t₀`.
