# Block-scalar characters of Jacquet constituents of square-integrable representations

Module `Langlands.Representation.Exponents.SquareIntegrableJacquetScalarBound`, namespace
`Langlands`.

## Notation

Let `p` be a prime, `F : PadicField p` a finite extension of `ℚ_p` and `T : F.TopologicalData`
its compatible topological data; `T.topology` is the topology of `F.Carrier` used throughout.
The Library defines

- `T.normalizedAbs`, the normalized absolute value `|x| = q^{-ord(x)}` with `q` the residue
  cardinality (and `|0| = 0`);
- `T.IsSquareIntegrable ρ`, square-integrability modulo the center of a representation `ρ` of
  `GL_n(F)`, for every Borel Haar measure on the central quotient
  (`Langlands.PadicField.TopologicalData.IsSquareIntegrable`);
- for a block shape `B` of `n` (an ordered decomposition `n = n_1 + ⋯ + n_r`, with
  `r = B.length`), the Levi group `B.Levi F.Carrier = ∏_j GL_{n_j}(F)`, the normalized Jacquet
  functor `T.normalizedJacquetFunctor B` along the standard upper block parabolic (normalized by
  the modulus `T.leviModulus B`), and the block-scalar homomorphism
  `B.blockScalarLevi F.Carrier : (F^×)^r →* B.Levi F.Carrier` sending `(a_1, …, a_r)` to the
  family of scalar matrices `(a_1 I_{n_1}, …, a_r I_{n_r})`;
- `SmoothRep.IsSubquotient S J`: `S` is isomorphic to a quotient of a subrepresentation of `J`;
- `T.IsRealPartOf χ x` for a character `χ : (F^×)^r →* ℂ^×` and `x ∈ ℝ^r`:
  `|χ(a)| = ∏_j |a_j|^{x_j}` for all `a`.

## Statement

`SquareIntegrableJacquetScalarBoundStatement` (universes `uF` for the field and `uV` for the
representation space) says the following. Let `n > 0`, let `π` be a smooth complex
representation of `GL_n(F)` with `T.IsSquareIntegrable π.representation`, let `B` be a block
shape of `n` with `r` blocks, and let `S` be an admissible irreducible smooth representation of
`B.Levi F.Carrier` that is a subquotient of the normalized Jacquet module
`(T.normalizedJacquetFunctor B).obj π`. Then there is a character `χ : (F^×)^r →* ℂ^×` such that

- the block scalars act on `S` through `χ`: `S(blockScalarLevi a) v = χ(a) v` for all `a` and all
  `v ∈ S`, and
- `|χ(a)| ≤ 1` for every `a ∈ (F^×)^r` with `|a_1| ≤ |a_2| ≤ ⋯ ≤ |a_r|`.

The theorem `squareIntegrableJacquetScalarBound` proves the statement.

For such `a`, every simple root `a ↦ a_j / a_{j+1}` of the block-scalar torus in the unipotent
radical of the upper block parabolic has absolute value at most `1`, so the second clause bounds
the central character of `S` on the closed contracting chamber of the split component of the
Levi.

## Proof

Since `S` is admissible and irreducible, its center acts through a scalar character `ω`
(`admissibleSchur_centralCharacter`, for the topological group structure
`T.leviTopologicalGroup B`). The block scalars are central
(`B.blockScalarToCenter F.Carrier`), so `χ = ω ∘ blockScalarToCenter` satisfies the first clause.
An irreducible representation is nonzero, and since `S` is smooth and `blockScalarLevi` is
continuous (`ProductLeviTemperedFactorization.continuous_blockScalarLevi`), the kernel of `χ` is
open (`Classification.HasScalarCharacter.isOpen_ker`). Hence `χ` has a real part `x`
(`exists_isRealPartOf`). The theorem `squareIntegrableActualJacquetCone` (proving
`SquareIntegrableActualJacquetConeStatement`) puts `x` in the open positive root cone: `Σ_j x_j = 0`
and every proper prefix sum `x_1 + ⋯ + x_k` (`0 < k < r`) is positive. In particular `x` is in the
closed cone (`IsPositiveRootCone.isClosedPositiveRootCone`), and `IsRealPartOf.isClosedPositiveRootCone_iff`
turns this into `|χ(a)| ≤ 1` whenever `j ↦ |a_j|` is monotone; this is Abel summation:
`log_q |χ(a)| = -Σ_j x_j ord(a_j)` with `ord(a_j)` antitone and the prefix sums of `x`
nonnegative with total `0`.

## Source

L. Clozel, *The Schwartz space of a reductive p-adic group*, in *Harmonic Analysis on Reductive
Groups* (W. Barker and P. Sally, eds.), Progress in Mathematics 101, Birkhäuser, 1991, §3, proof
of Proposition 4, printed p. 108: for an irreducible constituent `τ` of the normalized Jacquet
module of a tempered representation, with `ω` the restriction of the central character of `τ` to
the split component `A_M`, "the theory of exponents of Harish-Chandra and Casselman implies"
`|ω(a)| = ∏_α |a^α|^{λ_α}` with `λ_α ≥ 0`, `α` ranging over the simple roots of `A` in `N`, so
that `|ω(a)|` stays bounded where `|a^α| ≤ 1`. The statement here is the corresponding fact for the
standard block parabolics of `GL_n` and square-integrable `π`, where the exponents lie in the open
cone (Casselman's square-integrability criterion, in the form of
`SquareIntegrableActualJacquetConeStatement`), stated for the block-scalar torus with its
closed chamber `|a_1| ≤ ⋯ ≤ |a_r|` and the bound `1`.
