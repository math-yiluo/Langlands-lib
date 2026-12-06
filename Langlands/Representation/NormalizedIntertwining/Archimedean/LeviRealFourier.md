# Block Fourier coefficients along the blocks of the Levi

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealFourier`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `G = GL_N(ℝ)`, `B` a block shape of `N` with Levi `M = ∏_i GL_{n_i}(ℝ)`, and
`χ_s(m) = ∏_i |det m_i|^{s_i} · δ_P(m)^{1/2}` the inducing character. The Library's real
standard modules (`realStandardModule`) are cut out of principal series by the vanishing of
Fourier coefficients along rotations: for `p + 1 < N`, `r_p(θ) = blockRotation N p θ` is the
rotation by `θ` in the coordinates `p, p + 1`, and

  `blockFourierCoefficient N p k f g = ∫₀^{2π} f(r_p(θ) g) e^{-ikθ} dθ`.

This file relates these coefficients for `GL_{n_i}(ℝ)` and for `GL_N(ℝ)`: position `a` of
block `i` is position `start i + a` of `G` (`start i = n_1 + ⋯ + n_{i-1}`, the Library's
`RealLeviChart.start B.size i`), and the rotation in the coordinates `a, a + 1` of block `i`
embeds into `G` as the rotation in the coordinates `start i + a, start i + a + 1`. As a
consequence, restrictions to blocks (module `LeviRestriction`) and transfers (module
`LeviTransfer`) preserve the vanishing of Fourier coefficients. This is internal infrastructure
for comparing standard modules with block induction.

## Statements

- `block_eq_of_start_add_eq`: if `start j + b = start i + a` for positions `b` of block `j`
  and `a` of block `i`, then `j = i` and `b = a`.
- `start_add_lt`: `start i + a < N` for `a < n_i`.
- `leviEmbedding_blockSingle_blockRotation`: for `a + 1 < n_i`, the embedding into `G` of
  `ι_i(r_a(θ))` (block rotation in block `i`, identity in the other blocks) is
  `r_{start i + a}(θ)`.
- `inducingCharacter_blockSingle_blockRotation`: `χ_s(ι_i(r_a(θ))) = 1`.
- `blockFourierCoefficient_blockRestriction`: for `a + 1 < n_i`, every `k`, `f` and
  `g ∈ GL_{n_i}(ℝ)`, the `k`-th Fourier coefficient at `g` of the restriction of `f` to block
  `i` along the coordinates `a, a + 1` is
  `χ_s(ι_i g)⁻¹ · blockFourierCoefficient N (start i + a) k f (ι_i g)`.
- `blockFourierCoefficient_blockRestriction_eq_zero`: hence if the `k`-th Fourier coefficient
  of `f` along the coordinates `start i + a, start i + a + 1` vanishes at every point, so does
  that of its restriction to block `i` along the coordinates `a, a + 1`.
- `TransferData.blockFourierCoefficient_transfer_eq_zero`: let `D : TransferData ℝ B s V` and
  `κ` a smooth Iwasawa factor. Suppose `V_j ≤ V'_j` for all `j`, the spaces `V'_j` are stable
  under right translation by `GL_{n_j}(ℝ)`, and, for one block `i`, `a + 1 < n_i` and every
  function of `V'_i` is continuous and has vanishing `k`-th Fourier coefficient at `1` along
  the coordinates `a, a + 1`. Then for every `h` in the source `D.S` and every `g`, the `k`-th
  Fourier coefficient at `g` of the transfer `D.transfer κ h` along the coordinates
  `start i + a, start i + a + 1` vanishes.

## Proof notes

- `leviEmbedding_blockSingle_blockRotation` compares matrix entries in block coordinates
  (`B.indexEquiv`): the embedded element is `blockInclusionMatrix i (r_a(θ))` (module
  `LeviRestriction`), and the entries of both rotations are given by the Library's
  `RealBlockRotation.blockRotation_apply`. Entries in block `i` match after
  `start i + b = start i + a ↔ b = a`; entries in other diagonal blocks are those of the
  identity on both sides; entries off the diagonal blocks vanish on both sides, since the
  nonzero off-diagonal entries of `r_{start i + a}(θ)` lie in block `i`
  (`block_eq_of_start_add_eq`).
- `blockFourierCoefficient_blockRestriction`: the restriction at `r_a(θ) g` is
  `χ_s(ι_i(r_a(θ)) ι_i g)⁻¹ f(ι_i(r_a(θ)) ι_i g) = χ_s(ι_i g)⁻¹ f(r_{start i + a}(θ) ι_i g)`, because
  `ι_i(r_a(θ)) ∈ K_M` where `χ_s` is trivial.
- `blockFourierCoefficient_transfer_eq_zero`: as in the previous item,
  `Ψ(h)(r_{start i + a}(θ) g)` is the slice of `Ψ(h)` at `g` evaluated at `ι_i(r_a(θ))`, and this
  slice lies in the span of products of functions of the `V'_j` (`transfer_slice_mem_of`).
  The property "`θ ↦ φ(ι_i(r_a(θ)))` is continuous and `∫₀^{2π} φ(ι_i(r_a(θ))) e^{-ikθ} dθ = 0`"
  is linear in `φ` (`leviSpan_induction`). For a product `∏_j w_j(m_j)` with `w_j ∈ V'_j`, the
  function `θ ↦ ∏_j w_j(ι_i(r_a(θ))_j)` is `c · w_i(r_a(θ))` with `c = ∏_{j ≠ i} w_j(1)`, whose
  integral is `c` times the `k`-th Fourier coefficient of `w_i` at `1`, which vanishes.
