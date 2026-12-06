# Transfers into principal series

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransferPrincipalSeries`,
namespace `Langlands.NormalizedIntertwining.Archimedean.LeviTensor`.

Let `F = ℝ` or `ℂ` (any `RCLike F`), `G = GL_N(F)`, `B` a block shape of `N` with Levi
`M = ∏_i GL_{n_i}(F)`, `K = unitaryCompact F N`, and inducing character
`χ_s(m) = ∏_i |det m_i|_F^{s_i} · δ_P(m)^{1/2}`. Module `LeviTransfer` attaches to transfer
data `D : TransferData F B s V` (source space `S`, block spaces `U_i`, blockwise linear maps
`L_i : U_i → V_i`) and a smooth Iwasawa factor `κ : CompactFactor F N` the transfer

  `Ψ(h)(x) = χ_s(m(x)) · (⊗_i L_i)(slice_{κ(x)} h)(m(x))`  (`D.transfer κ`),

where `x = p(x) κ(x)` and `m(x)` is the Levi part of `p(x)`. This file shows that when the
target spaces lie in block principal series, `Ψ` takes values in a principal series of `G`:
for characters `χ` of the positions of `G` and `χb_i` of the positions of block `i` with

  `χ_{(i, a)}(x) = χb_{i, a}(x) · |x|_F^{s_i}`  (hypothesis `hχ`, `|x|_F = ‖x‖^{[F:ℝ]}`),

`V_i ≤ PS(χb_i)` for all `i` implies `Ψ(h) ∈ PS(χ)`, and `Ψ(h)` is `K`-finite. This is the
direction "block induction of principal series is a principal series" of transitivity of
induction (Moeglin–Waldspurger 1989, Chapter I, use it implicitly); the file is internal
infrastructure.

## Statements

- `leviSpan_principalSeries_borel`: if `φ` lies in the span of products of functions of the
  block principal series `PS(χb_i)` (`leviSpan fun i => principalSeries F n_i (χb i)`), then
  for diagonal entries `e`, blockwise upper unipotent `u` and every `m ∈ M`,
  `φ((diag(e_j) u_j)_j · m) = (∏_j χb_j(e_j)) · φ(m)`, where `χb_j(e_j)` is the block
  principal-series character (`principalSeriesCharacter F n_j (χb j) (e j)`).
- `TransferData.transfer_mem_principalSeries` (under `hχ`): if `V_i ≤ PS(χb_i)` for every `i`
  (`hVPS`), then `D.transfer κ h ∈ principalSeries F N χ` for every `h ∈ D.S`.
- `TransferData.finiteDimensional_transfer_translates`: for `h ∈ D.S`, the right
  `K`-translates of `D.transfer κ h` span a finite-dimensional space.
- `TransferData.transfer_mem_kFiniteFunctions`: for `h ∈ D.S` and any space `W` containing
  `D.transfer κ h`, `D.transfer κ h ∈ kFiniteFunctions W K`.

## Proof notes

- `leviSpan_principalSeries_borel` is proved by `leviSpan_induction` (module `LeviTensor`):
  the identity is linear in `φ`, and for a product `∏_j w_j(m_j)` of block principal-series
  functions it is the product of the transformation laws of the `w_j`.
- `transfer_mem_principalSeries` applies the criterion `mem_principalSeries_of_slice` (module
  `LeviPrincipalSeries`): `Ψ(h)` is smooth (`transfer_smooth`) and left `U_P`-invariant
  (`transfer_unipotent`); every slice of `Ψ(h)` lies in the span of products of functions of
  the `PS(χb_i)` by `transfer_slice_mem_of`, since `V_i ≤ PS(χb_i)` and the block principal
  series are stable under right translation (`rightTranslation_mem_principalSeries`); so
  `leviSpan_principalSeries_borel` at `m = 1` gives the slice transformation law the
  criterion asks for.
- `finiteDimensional_transfer_translates`: `Ψ` commutes with right translation by `K`
  (`transfer_rightTranslation`), so the span of the `K`-translates of `Ψ(h)` lies in the image
  under `Ψ` of the finite-dimensional span of the `K`-translates of `h` (field `finite` of the
  transfer data).
- `transfer_mem_kFiniteFunctions` combines this with `mem_kFiniteVectors_iff`.
