# Intertwiners to the reversed block induction

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof`,
namespace `Langlands.NormalizedIntertwining.Archimedean`.

## Statement

`reverseInducedKernel : ReverseInducedKernelStatement` (statement in module
`ReverseInducedKernel`). For `F = ℝ` and `F = ℂ` and their parameter systems
(`realParameterSystem`, `complexParameterSystem`), let `B` be a block shape of `N` and `δ_i`
irreducible admissible blocks of `GL_{n_i}(F)`, each a discrete-series block
(`IsDiscreteSeriesBlock`). Let `s` be complex parameters with `Re s_1 ≥ ⋯ ≥ Re s_r`. Then
every `(𝔤, K)`-map `T` from the block induction `I(δ, s)_K` to the induction of the reversed
blocks with reversed parameters, `I(w δ, w s)_K` for the longest permutation `w`, vanishes on
every proper `(𝔤, K)`-submodule of `I(δ, s)_K`.

The theorem is the conjunction of `realReverseInducedKernel` (module `LeviRealStandard`) and
`complexReverseInducedKernel` (module `LeviComplexStandard`).

## Mathematical origin

This is the representation-theoretic half of Moeglin–Waldspurger (1989), §I.2 (1): the kernel
of the normalized operator for the longest permutation is the largest proper submodule. The
Library's `LanglandsQuotientImageReduction` (module `ReverseInducedKernel`) is a proposition:
it states the implication from `TemperedHolomorphyStatement` (holomorphy and nonvanishing of
normalized operators for tempered blocks, §I.1 (2)) and `ReverseInducedKernelStatement` to
`LanglandsQuotientImageStatement` (§I.2 (1)). The role of the theorem proved here in that
implication is the following. A value `A` of the normalized operator for the longest
permutation at `s` is a `(𝔤, K)`-map `I(δ, s)_K → I(w δ, w s)_K`, so its kernel is a
`(𝔤, K)`-submodule; when `A ≠ 0` (which §I.1 (2) supplies, since discrete-series blocks are
tempered) the kernel is proper; and `reverseInducedKernel` makes it contain every proper
`(𝔤, K)`-submodule, so it is the largest one.

The proof does not follow the regrouping and cocycle argument of Moeglin–Waldspurger. The
Library already proves the kernel property for real and complex standard modules: every
`(𝔤, K)`-map from a Langlands-ordered standard module to the standard module of the reversed
list vanishes on every proper `(𝔤, K)`-submodule (`realReverseIntertwinerKernelReduction`
with its proved inputs, `complexReverseIntertwinerKernelReduction`). What remains is to
identify the block induction of discrete-series blocks with a standard module. This is
"induction in stages", which Moeglin–Waldspurger use implicitly in Chapter I.

## Implemented proof

The proof identifies `I(δ, s)_K` with the `K`-finite functions of the standard module of
the list `ds` of the parameters of the `δ_i`, twisted by `|det|^{s_i}`. It then transports
the Library's kernel property along this identification.

1. **Block isomorphisms** (`exists_blockEquiv`, `exists_complexBlockEquiv`). A discrete-series
   block `δ_i` has a Langlands parameter `[x_i]` consisting of one block (real) or one
   character of `GL_1(ℂ)` (complex). The parameter map from the standard module of `[x_i]` to
   `δ_i` is a nonzero `(𝔤, K)`-map. It is injective because that standard module is
   irreducible (`realTemperedStandardIrreducible`, `complexTemperedStandardIrreducible`), and
   surjective because `δ_i` is irreducible.
2. **Transfers between functions on `G` and block inductions** (modules `LeviTensor`,
   `LeviDerivative`, `LeviIwasawa`, `LeviTransfer`). Let `x = p(x) κ(x)` be a smooth Iwasawa
   decomposition with Levi part `m(x)` of `p(x)`. Given blockwise linear maps `L_i` that
   commute with right translation by `K_i` and with right derivatives, the formula
   `Ψ(h)(x) = χ_s(m(x)) · (⊗_i L_i)(slice_{κ(x)} h)(m(x))` defines a linear map `Ψ`. It
   commutes with right translation by `K` and with right derivatives, and transfers compose
   (`transfer_transfer`).
3. **Principal series in stages** (modules `LeviPrincipalSeries`, `LeviRestriction`,
   `LeviTransferPrincipalSeries`). The inducing character of the twisted list `ds` at entry
   `a` of block `i` is the character of `[x_i]` at `a` times `|·|_F^{s_i}`
   (`realPositionCharacter_twistedList`, `complexPositionCharacter_twistedList`). With this
   relation, block restrictions of `K`-finite principal-series functions lie in the block
   principal series, and transfers of block principal-series data lie in the principal
   series of `G`.
4. **Fourier conditions** (module `LeviRealFourier`, real case only). Real standard modules
   are cut out of principal series by the vanishing of Fourier coefficients along rotations
   at the induced blocks. These conditions pass to block restrictions and to transfers
   (`blockRestriction_mem_realStandardModule`, `transfer_mem_realStandardModule`). Complex
   standard modules are principal series, so no such conditions occur.
5. **Assembly** (module `LeviGKEquiv`, `exists_inducedEquiv`). From the block isomorphisms
   `E_i`, the forward transfer (block restrictions followed by `E_i`) and the backward
   transfer (slices followed by `E_i⁻¹`) are mutually inverse. They give a linear isomorphism
   between the `K`-finite functions of the standard module of `ds` and `I(δ, s)_K` that is a
   `(𝔤, K)`-map (`exists_realInducedEquiv`, `exists_complexInducedEquiv`).
6. **Transport of the kernel property.** If every `x_i` has real exponent `0` and `Re s_i`
   is antitone, then `ds` is Langlands-ordered. Reversing the blocks and parameters reverses
   `ds` (`realTwistedList_revPerm`, `complexTwistedList_revPerm`). Step 5 applied to `(δ, s)`
   and to the reversed data gives isomorphisms `e₁` and `e₂`. The Library's kernel property
   for the standard module of `ds` and its reverse transfers along `e₁` and `e₂` by
   `le_ker_of_linearEquiv` (module `LeviGKEquiv`).

The Lean proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Reference

C. Moeglin, J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
605–674, Chapter I, §I.2 (1).
