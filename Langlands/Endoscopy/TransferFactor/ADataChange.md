# The change of `a`-data: the factor of Langlands–Shelstad Lemma 3.2.C (statements)

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
(1987), §3.2, Lemma 3.2.C with Lemma 3.2.D (p. 23), and §3.3, Lemma 3.3.C (p. 24).

The module `Langlands.Endoscopy.TransferFactor.ADataChange` defines one product of character
values and states two propositions. It proves neither proposition.

## `aDataChangeFactor`

For a representation `ρ` of `Aut(K/F)` on a lattice `X`, finite sets `R`, `RH ⊆ X`, χ-data `χ`
and two families `a`, `a' : X → Kˣ`,

`aDataChangeFactor ρ R RH χ a a' = ∏_O χ_α(a'_α / a_α)`,

where `O` runs over the Galois orbits of `R \ RH` (`orbits ρ (R \ RH)`) that are symmetric
(`IsSymmetric ρ`: the orbit contains `-α`), and `α = O.out` is the representative chosen by
`Quotient.out`. With `R` the roots of `T` and `RH` the roots coming from `H`, and with
`b_α = a'_α / a_α`, this is the product `∏_α χ_α(b_α)` of LS Lemma 3.2.C, taken "over
representatives `α` for the symmetric orbits of `Γ` in the roots of `T` that are outside `H`".
Its inverse is the product of LS Lemma 3.3.C.

LS note after Lemma 3.2.C that `b_α ∈ F_{±α}^×`, that on `F_{±α}^×` the character `χ_α` of a
symmetric orbit is the quadratic character of `F_α / F_{±α}`, and that `χ_α(b_α) = χ_{σα}(b_{σα})`.
So the value does not depend on the representative, and for χ-data and `a`-data it does not depend
on the χ-data either. The definition still takes `χ` as an argument, as LS write the product.

## `DeltaIADataChangeStatement` (LS Lemma 3.2.C)

The binders are those of `DeltaZeroADataChangeStatement` (module
`Langlands.Endoscopy.TransferFactor.RelativeSteps`), without the absolute value `v`, which
`Δ_I` does not use. Assume the following:

* the fixed data satisfy `IsQuasiSplitTransferData`;
* `γ_G` is strongly regular (`IsStronglyRegularPoint`);
* the choices `c` are admissible for `(γ_H, γ_G)` (`IsQuasiSplitChoice`), and so are the choices
  `{ c with aData := aData }`, obtained from `c` by replacing only the `a`-data `c.aData` by
  `aData`.

Then

`deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc aData c.sT =
  deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData c.sT *
    aDataChangeFactor ρ R RH c.chi c.aData aData`

in `ℂˣ`. Here `ρ` is the Galois action on the characters of `T = c.torus`, `R = rootFinset K
c.inclusion` are the roots of `T` in `G`, and `RH = rootFinsetFrom K c.inclusion c.inclusionH
c.embedding` are the roots coming from `H`. That is, `Δ_I` for the new `a`-data is `Δ_I` for the
old ones times `∏ χ_α(b_α)`, with `b_α = aData_α / c.aData_α` and the χ-data `c.chi`, as in
LS Lemma 3.2.C.

LS prove Lemma 3.2.C as follows. By (2.3.2), `Δ_I` is multiplied by `⟨b, s_T⟩`, where `b` is the
class of a cocycle built from the `b_α`. The contribution of an asymmetric orbit is trivial
(Lemma 2.2.C). Lemma 3.2.D computes the contribution of a symmetric orbit `±O`: it is `1` if `O`
lies in the roots of `H` and `χ_α(b_α)` otherwise.

The hypothesis `IsStronglyRegularPoint` and the admissibility of both choices are the hypotheses
of the a-data step `DeltaZeroADataChangeStatement`. Admissibility gives the existence of the
`Δ_I` values that the total function `deltaI` (an `Exists.choose`) picks. Comparing the two
`Exists.choose` terms therefore also uses the independence of the value of `Δ_I` from the
auxiliary data in `IsDeltaIValue` (LS (2.3), Lemma 2.3.A).

## `DeltaZeroADataChangeReductionStatement`

`DeltaIADataChangeStatement → DeltaZeroADataChangeStatement`: the change of `Δ_I` under a change
of `a`-data implies the a-data step of the proof of LS Theorem 3.7.A. This is how LS combine
Lemmas 3.2.C and 3.3.C in the proof of Theorem 3.7.A (p. 28). The changes of `Δ_I` and `Δ_II`
are inverse to each other, and `Δ_III₁`, `Δ_III₂` and `Δ_IV` do not involve the `a`-data.
Provenance: derived; it is an internal step that splits the a-data step into its `Δ_I` part and
the rest.
