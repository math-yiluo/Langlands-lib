# A test section supported on the open cell

This module constructs, for a block shape `B` of `N`, blocks `π` and a nonzero linear form
`ω` on the block tensor, one section of the block-induced representation whose block Jacquet
integral along `jacquetCell F B μ` converges absolutely and equals `1` at every parameter
`t`, after transport from parameter `0` by `extendParameterEquiv π 0 t`.

Mathematically this is the standard nonvanishing argument for Jacquet integrals (Jacquet's
treatment of the integral; AGIKMS §1.8 uses it to normalize the Jacquet family): take a
section supported in the open Bruhat cell `P w⁻¹ N'`, with `N' = w N_Q w⁻¹` the reversed
radical, whose restriction to `w⁻¹ N'` is a constant vector on a small compact open subgroup
`W ⊆ N'` on which the Whittaker character is trivial. Then the integrand is the indicator of
`W` with value `ω(v₀)`, and the integral is `μ(W) ω(v₀)`.

Notation: `P = B.parabolic F.Carrier` is the upper block parabolic,
`Q = B.oppositeUnipotentSubgroup F.Carrier` its opposite radical, `w = long F B`,
`N' = B.reverse.unipotentSubgroup F.Carrier`, `K = maximalCompact F.canonicalTopologicalData N`
and `χ = entrywiseCharacter ψ.complex N` on the upper unipotent group.

## Declarations

- `eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic B R`: over any field `R`,
  `P ∩ Q = 1`. An element of `Q` is block lower unitriangular, an element of `P` is block
  upper triangular, so all off-diagonal blocks and the diagonal blocks are those of `1`.
- `exists_openSubgroup_subset_parabolic_mul_opposite F B`: some open subgroup of
  `GL_N(F)` lies in `P Q`. It is the block Iwahori factorization of a compact open subgroup
  (`BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization`) applied to `k⁻¹`.
- `isOpen_cosetOrbit_parabolic_opposite F B`: the `Q`-orbit of the base coset in `P\G`
  (`Geometric.cosetOrbit P Q 1`) is open, from the previous item and
  `Whittaker.isOpen_cosetOrbit_one`.
- `long_mem_maximalCompact F B`: `w ∈ K` (it is a permutation matrix,
  `weylRepresentative_mem_maximalCompact`); `isOpen_maximalCompact' F`: `K` is open.
- `oppositeToReverse F B : Q →* N'` (`q ↦ w q w⁻¹`) and `reverseToOpposite F B : N' → Q`
  (`n ↦ w⁻¹ n w`), mutually inverse (`oppositeToReverse_reverseToOpposite`,
  `reverseToOpposite_oppositeToReverse`) and continuous.
- `cellSubgroup F B ψ`: the subgroup `W = N' ∩ K ∩ ker χ` of `N'`. It is open
  (`isOpen_cellSubgroup`, using `isOpen_ker_entrywiseCharacter` from the module
  `BlockJacquetProof.Extension`) and compact (`isCompact_cellSubgroup`, as a closed subset
  of the compact set `N' ∩ K`); `cellSubgroup_le_maximalCompact` and
  `entrywiseCharacter_of_mem_cellSubgroup` record its two defining properties.
- `oppositeCellSubgroup F B ψ`: the open subgroup `w⁻¹ W w` of `Q`, the preimage of `W`
  under `oppositeToReverse` and also its image under `reverseToOpposite`
  (`oppositeCellSubgroup_eq_image`); it is compact (`isCompact_oppositeCellSubgroup`).
- `isSmooth_standardInducing F B π s`: the inducing representation of `P` in the standard
  model, the modulus twist of `leviAction F B π s` composed with the Levi projection, is
  smooth.
- `exists_cellSection F B ψ π v₀`: there is a section `b` of
  `(standard F B).sections (leviAction F B π 0)` with `b(w⁻¹ n) = v₀` for `n ∈ W` and
  `b(w⁻¹ n) = 0` for `n ∈ N' \ W`.
- `exists_inducedCellSection F B ψ π v₀`: there is `b : induced F.canonicalTopologicalData B π 0`
  such that for every parameter `t` the section `source F B π t (extendParameterEquiv π 0 t b)`
  has the same values on `w⁻¹ N'` as in `exists_cellSection`.
- `cellIntegrand_eq_indicator`: for any section `f` at any parameter with those values on
  `w⁻¹ N'`, the integrand `cellIntegrand F B π μ ψ ω t f` (module `BlockJacquetProof.Extension`)
  is the indicator of `W` with value `ω v₀`.
- `hasIntegral_of_eval_cell`: for such `f`, `(jacquetCell F B μ).HasIntegral` holds with
  value `μ(W) · ω v₀`, where `μ(W)` is the real cell measure of `W`.
- `cellSubgroup_measureReal_pos F B ψ μ`: `0 < μ(W)`, because `W` is open and nonempty and
  compact and the cell measure is a Haar measure.
- `exists_normalizedCellSection F B ψ π μ hω`: if `ω ≠ 0`, there is
  `b : induced F.canonicalTopologicalData B π 0` such that for every
  `t : Fin B.length → ℂ`,
  `(jacquetCell F B μ).HasIntegral (entrywiseCharacter ψ.complex N) (standard F B) (leviAction F B π t) ω (source F B π t (extendParameterEquiv π 0 t b)) 1`.

## Proofs

**`exists_cellSection`.** By `P ∩ Q = 1` the stabilizer `Geometric.orbitStabilizer P Q 1` is
trivial, so the function `f₀ : Q → V`, the indicator of `w⁻¹ W w` with value `v₀`, satisfies
the stabilizer covariance trivially. It is right invariant under `w⁻¹ W w` and has compact
support, so `Induction.compactFunctionOf` makes it a compactly supported function on the
orbit. Since the orbit `P\P Q` is open (`isOpen_cosetOrbit_parabolic_opposite`), and closed in
itself, `Geometric.closedOrbitSectionExtension` extends it to a smooth section `f` of the
representation induced from the smooth representation of `isSmooth_standardInducing`, with
`f(q) = f₀(q)` for `q ∈ Q`. The required section is the right translate of `f` by `w`:
its value at `w⁻¹ n` is `f(w⁻¹ n w) = f₀(reverseToOpposite n)`, which is `v₀` exactly when
`n ∈ W`.

**`exists_inducedCellSection`.** Take `b = (source F B π 0)⁻¹` of the section of
`exists_cellSection`. By `inducedEval_extendParameter`, the transport of `b` to parameter
`t` has value `iwasawaTwist(g) · b(g)` at `g`. For `n ∈ W` the element `w⁻¹ n` lies in `K`
(both `w` and `n` do), where `iwasawaTwist` is `1` (`iwasawaTwist_of_mem`); for `n ∉ W` the
value of `b` is already zero.

**`exists_normalizedCellSection`.** Choose `v` with `ω v ≠ 0` and put
`v₀ = (μ(W) ω v)⁻¹ v`, which is defined because `μ(W) > 0`. The section of
`exists_inducedCellSection` for `v₀` has, at every `t`, integral `μ(W) ω(v₀) = 1` by
`hasIntegral_of_eval_cell`.
