# The centralizer of `γ_T` for admissible choices, Weil-type group: proof

Module `Langlands.Endoscopy.TransferFactor.WeilChoiceCentralizerProof`.

`Langlands.Endoscopy.TransferFactor.Weil.choiceCentralizerLeTorus` proves
`Weil.ChoiceCentralizerLeTorusStatement.{u}` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`). Assume the data satisfy
`Weil.IsQuasiSplitTransferData` (module `Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`),
`γ_G ∈ G(F)` is strongly regular (`IsStronglyRegularPoint F K γG`), and `c` is a set of admissible
choices for `(γ_H, γ_G)` (`IsQuasiSplitChoice … γH γG c`). Then every `g ∈ G(K)` commuting with
`γ_T = i(c.image)` lies in `i(T(K))`, where `i = c.inclusion`.

The fact comes from Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §3.1, where `T` is the centralizer of the strongly regular `γ`.

## Implemented proof

The proof is that of `Langlands.Endoscopy.TransferFactor.choiceCentralizerLeTorus` (module
`Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof`, whose page describes the argument).
Of the fixed data it uses only that `G` is smooth, and `Weil.IsQuasiSplitTransferData` supplies
this through its field `reductive` exactly as the structure `IsQuasiSplitTransferData` does.

`choiceCentralizerLeTorus` takes the maximal torus `i''` and the centralizer description of `γ_G`
from `IsStronglyRegularPoint`. From the field `deltaIIIOne` of `IsQuasiSplitChoice` (through
`IsDeltaIIIOneValue`, `IsInvariantClass` and `IsInvariantCocycle`) it takes `h ∈ G_sc(K)` whose
image `x ∈ G(K)` satisfies `x γ_G x⁻¹ = γ_T`. Smoothness of `G` comes from
`hdata.reductive.smooth`. Then the Library lemma `centralizer_le_torusPoints_of_conj` (module
`Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof`) is applied with `i = c.inclusion`,
`y = γ_G` and `p = c.image`, both extended to `K`: if the centralizer of `y ∈ G(K)` is
`i''(T''(K))` and `x y x⁻¹ = i(p)` with `p ∈ T(K)`, then the centralizer of `i(p)` lies in
`i(T(K))`. That lemma works over `K` with the maximal tori `i_K` and `i''_K` of `G_K` (Milne,
*Algebraic Groups*, Theorem 17.82) and the density of `K`-points of smooth `K`-schemes, and does
not descend a torus to `F`.
