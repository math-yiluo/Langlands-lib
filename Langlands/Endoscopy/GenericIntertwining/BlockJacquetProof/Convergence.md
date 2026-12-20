# Ordinary convergence of the block Jacquet integral

Module `Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Convergence`,
namespace `Langlands.Endoscopy.GenericIntertwining.BlockModels`.

## Main result

`exists_integrable_jacquet`: let `B` be a block shape of rank `N` over a
`PadicField` `F`, with blocks `π_i` that are irreducible and tempered. Let
`ψ` be a unitary additive character, `μ` an additive Haar measure on `F`, and
`ω` a Levi Whittaker functional on `π_1 ⊗ ⋯ ⊗ π_r` (a member of `functionals`
for `leviUpperUnipotent B` and `leviWhittakerCharacter B ψ.complex`, acting
through `leviTensor T B π 0`). Then there is one real `c` such that for every
`s` with `Re(s_i - s_j) > c` whenever `i < j`, and every section `f` of the
induced representation `(standard F B).ind (leviAction F B π s)`, the
integrand of the Jacquet cell `jacquetCell F B μ` is integrable:

`n ↦ ω(f(w⁻¹ n)) χ(n)⁻¹`, for `n` in the reversed block radical `N'`,

for `w = long F B`, the character `χ = entrywiseCharacter ψ.complex N`, and
the measure `(jacquetCell F B μ).μ`.

## Provenance

The Jacquet integral of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.8, p. 27,
is defined by absolute convergence in a shifted positive chamber and then
continued holomorphically. This module proves that convergence for the
standard block models. The argument is the classical one: Iwasawa
decomposition of the integration variable, polynomial growth of the Whittaker
functional on the Levi, and comparison with a spherical function whose
intertwining integral converges (Gindikin–Karpelevich). The proof assembles
results already in the Library, mainly from
`Representation.NormalizedIntertwining.UnnormalizedDecay`,
`UnnormalizedRegion`, `Group.GL.PositiveIntertwiningSpherical` and
`Group.GL.InversionUnipotentHaar`. The growth of `ω` is
`BlockJacquetProof.TensorGrowth`.

Throughout, `σ = Fin.revPerm` reverses the blocks,
`τ = B.blockPermutation σ⁻¹`, and `w = long F B` equals
`weylRepresentative B σ` (`long_eq_weylRepresentative`, from `long_eq`).

## The cell and its measure (section `Cell`, rank `m + 1`)

- `oppositeUnipotent_apply_of_lt`: entries above the diagonal of the opposite
  block radical vanish.
- `reverse_unipotentSubgroup_eq`: the reversed block radical
  `B.reverse.unipotentSubgroup` is the inversion subgroup
  `inversionUnipotent F τ`. One inclusion is
  `inversionUnipotent_le_unipotentSubgroup` for `σ`. For the other, if
  `n ∈ N'`, then `w⁻¹ n w` lies in the opposite radical (`mem_reverse`). Its
  entry at `(τ⁻¹ i, τ⁻¹ j)` is `±n_ij` (`weylRepresentative_inv_conj_entry`),
  and it vanishes when `τ⁻¹ i < τ⁻¹ j`.
- `reverseCoordinates`: the homeomorphism from the inversion coordinates
  `InversionRoot τ → F` to `N'` given by `inversionCoordinates`.
- `reverseMeasure`: the product measure `μ^{InversionRoot τ}` transported to
  `N'`. `reverseMeasure_isHaar`: it is a Haar measure. Left invariance is
  `inversionCoordinates_mul_measurePreserving`; it is finite on compacts and
  positive on opens because `reverseCoordinates` is a homeomorphism.
- `reverse_locallyCompact`, `reverse_secondCountable`: instances on `N'`,
  transported along `reverseCoordinates`.
- `jacquetCell_eq_smul`: the Jacquet cell measure is a finite multiple of
  `reverseMeasure`, by uniqueness of Haar measure
  (`Measure.isMulLeftInvariant_eq_smul`).
- `integrable_of_comp_reverseCoordinates`: a function on `N'` whose composite
  with `reverseCoordinates` is integrable for the product measure is
  integrable for the Jacquet cell measure.

## The majorant (section `Majorant`)

- `integrable_sphericalMajorant`: if the comparison character
  `sphericalChar β` satisfies the root condition (`RootCondition`) for `τ`,
  then `X ↦ φ_β(τ⁻¹ n(X))` is integrable for the product measure. Here
  `φ_β` is the spherical function `spherical` and `n(X)` is the point of
  `inversionUnipotent F τ` with coordinates `X`. This is
  `intertwining_spherical_lt_top`.

## Growth on the embedded Levi (section `Growth`)

- `blockNorm_leviEquiv_symm_le`: each block of a Levi element `x` has norm at
  most `‖x‖` (`residueGLNorm`). The entries of the blocks of `x` and of `x⁻¹`
  are entries of `x` and of `x⁻¹`.
- `exists_levi_growth`: `|ω(π_0(x) w)| ≤ C_w ‖x‖^D` for `x` in the embedded
  block Levi, with `π_0 = leviAction F B π 0`. This combines
  `exists_tensor_growth` and the previous item; the exponent is the block
  exponent times the number of blocks.

## The pointwise bound (section `Pointwise`)

- `norm_eval_long_le`: suppose the values `v = f(κ w⁻¹)`, `κ ∈ GL_N(O)`, satisfy
  `|ω(π_0(x) v)| ≤ C ‖x‖^D`. Then for `n` in `inversionUnipotent F τ`,
  `|ω(f(w⁻¹ n))| ≤ C φ_β(τ⁻¹ n)` with `β = betaChar F B ((m + 1) D) χ_s`
  and `χ_s = parameterMap F B (parameterPoint T s)`. Proof: write
  `w⁻¹ n w = p κ` with `p` in the parabolic and `κ ∈ GL_N(O)`
  (`exists_parabolic_mul_compactOpen`), so `w⁻¹ n = p (κ w⁻¹)`. The section
  transforms as `f(p y) = δ_P^{1/2}(p) π_s(m_p) f(y)` (`OpenCell.eval_mul`),
  where `m_p` is the Levi projection. `δ_P^{1/2}(p)` is the Levi half modulus
  at `m_p` (`Aubert.General.closedHalfCharacter_eq_comp_projection`), and
  `π_s = χ_s π_0` (`inducingAction_eq_twist`). So `|ω(f(w⁻¹ n))|` is at most
  `C |δ_P^{1/2}(m_p)| |χ_s(m_p)| ‖m_p‖^D`, and `weight_le_spherical` bounds
  this by `C φ_β(w⁻¹ n w)`. Finally `spherical_inversionSection` rewrites
  `φ_β(w⁻¹ n w)` as `φ_β(τ⁻¹ n)`.

## Assembly (section `Assembly`)

- `exists_integrable_jacquet_succ`: the main result in rank `m + 1`. Take `D`
  from `exists_levi_growth`, and take `c` from `exists_forall_mem_decayRegion`
  for `σ` and `E = (m + 1) D`; every inversion `(k, l)` of `σ` has `k < l`.
  For `s` in the region, `χ_s` lies in `decayRegion`, which is the root
  condition for `betaChar`. A section is locally constant, so it takes
  finitely many values on the compact set `GL_N(O) w⁻¹`; the sum of their
  constants is a uniform `C`. The integrand is continuous and, by
  `norm_eval_long_le` and `|χ(n)| = 1`, bounded by `C φ_β(τ⁻¹ n)`. This bound is
  integrable for the Jacquet cell measure by `integrable_sphericalMajorant` and
  `integrable_of_comp_reverseCoordinates`.
- `exists_integrable_jacquet`: the main result for every rank. In rank `0`
  the cell is the trivial group and its Haar measure is finite, so every
  function on it is integrable.
