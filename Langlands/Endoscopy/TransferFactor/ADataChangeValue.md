# The change of `a`-data for the values of `Δ_I` (statements)

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §3.2, Lemma 3.2.C and Lemma 3.2.D with their proofs (pp. 23–24 of the registered file,
which is paginated 1–50), and §2.3 for the splitting invariant.

The module `Langlands.Endoscopy.TransferFactor.ADataChangeValue` states two propositions and
proves neither. It imports `Langlands.Endoscopy.TransferFactor.ADataChange` (for
`aDataChangeFactor` and `DeltaIADataChangeStatement`) and
`Langlands.Endoscopy.TransferFactor.DeltaIUniqueness` (for `DeltaIChoiceValueEqStatement`).

## `DeltaIValueADataChangeStatement` (the computation of LS Lemmas 3.2.C and 3.2.D)

The binders and hypotheses are those of `DeltaIADataChangeStatement`: the fixed data satisfy
`IsQuasiSplitTransferData`, `γ_G` is strongly regular (`IsStronglyRegularPoint`), and the choices
`c` and `{ c with aData := aData }` are both admissible for `(γ_H, γ_G)`
(`IsQuasiSplitChoice`). The conclusion is about values of `Δ_I` rather than about the function
`deltaI`: for every `v : ℂˣ`,

`IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT v →
  IsDeltaIValue F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT
    (v * aDataChangeFactor ρ R RH c.chi c.aData aData)`,

with `ρ` the Galois action on the characters of `T = c.torus`, `R = rootFinset K c.inclusion` the
roots of `T` and `RH = rootFinsetFrom K c.inclusion c.inclusionH c.embedding` the roots coming
from `H`. `IsDeltaIValue` (module `Langlands.Endoscopy.TransferFactor.SplittingInvariant`) says
that `v` is the Tate–Nakayama pairing `⟨λ(T_sc), s_T⟩` of a splitting invariant `λ(T_sc)`, built
from an `F`-splitting of `G_sc` and the `a`-data transported to `T_sc`, with `s_T`.

This is the content of the proof of LS Lemma 3.2.C. By (2.3.2), replacing the `a`-data by
`a'_α = a_α b_α` multiplies the pairing by `⟨b, s_T⟩`, where `b` is the class of the cocycle
`σ ↦ ∏_{q_{1,σ}} b_α^{α^∨}` that LS build from a gauge `q` on the roots (the choice of `q` does
not matter, Lemma 2.2.C). LS split `b` into the contributions `b_{±O}` of the Galois orbits; for
asymmetric `O` the class is trivial (Lemma 2.2.C), and Lemma 3.2.D computes `⟨b_O, s_T⟩` for
symmetric `O`: it is
`1` if `O` lies in the roots of `H`, and `χ_α(b_α)` otherwise, through the torus
`T_O = Res_{F_{±α}/F} T_α`, restriction of scalars for Tate–Nakayama duality, and the
computation (1.1) for the one-dimensional anisotropic torus `T_α`. The product of these values is
`aDataChangeFactor ρ R RH c.chi c.aData aData`.

## `DeltaIADataChangeFromValueStatement`

`DeltaIChoiceValueEqStatement → DeltaIValueADataChangeStatement → DeltaIADataChangeStatement`.
The function `deltaI` picks a value of `Δ_I` when one exists; the admissibility of `c` gives one.
The first hypothesis (module `Langlands.Endoscopy.TransferFactor.DeltaIUniqueness`) says that,
for data satisfying `IsQuasiSplitTransferData`, strongly regular `γ_G` and admissible choices,
every value of `Δ_I` equals `deltaI`. With it, the change of values
`DeltaIValueADataChangeStatement` becomes the change of `deltaI` stated in
`DeltaIADataChangeStatement` (LS Lemma 3.2.C), which LS state for the well-defined `Δ_I`.
Provenance: derived; it is an internal step that separates the cocycle computation of LS
Lemmas 3.2.C and 3.2.D from the uniqueness of the value of `Δ_I`.
