# Proof of the mixed lift in a fixed packet family with component-tempered input

The theorem `mixedComponentLiftFamily` proves `MixedComponentLiftFamilyStatement`. That statement constructs `StarLiftC` for the mixed reduction in case (4c) of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §7.6, pp. 132–137. The proof assembles proved statements of the Library. It does not follow the source text line by line. Throughout, `lem` is the hypothesis `MixedLift.Lemmas` and `J.ψ` is the Arthur parameter recorded in an input `J : MixedMember.Input`.

## The source with product coordinates

Let `Q A J` be the condition that `J.b = b` and `MixedComponentProducts.FamilyFirst A J`. The first step shows that every Arthur parameter `ψ` on the smaller residual group with a trace witness in the original Weil coordinates has a selection `A` and an input `J` at the inducing occurrence of `A` with `J.dim = c.X.dim`, `HEq J.ρ ρ`, `J.ψ = ψ` and `Q A J`.

1. `mixedComponentSourceFamily` proves `MixedComponentSourceFamilyStatement`. It is applied with `lem.independent`, the tempered membership `D.tempD` and the group equality `D.groupD` from the models, the vanishing outside the parameter support, and the order chosen from `FamilyOrders` for each selection. It returns a selection `A` and an input `J₀` with `J₀.ψ = ψ`.
2. `FamilyOrders` at `A` gives an order `O : MixedComponentSource.FamilyOrder A b ρ` together with `FamilyProduct` for its induction family `O.D`.
3. `mixedComponentEmbeddingFamily` proves `MixedComponentEmbeddingFamilyStatement`. At `A` it gives two facts. For every length `e > C.d` of the parity of `C.d`, the negative Jacquet operator `I.run.N e` vanishes on the inducing class. Every `MixedComponentEmbedding.FamilyNegative` datum gives an embedding of the inducing representation.
4. These facts complete a `MixedStandard.Packing`. The length `C.d + 2(j+1)` is larger than `C.d` and has its parity. The vanishing at this length contradicts the conclusion of the first-exponent test `O.first`. Hence there is no embedding with initial singleton at index `j+1`, which is the field `maximal`. The embedding obtained from `O.projection` is the field `embeds`. All other fields are those of `O`.
5. `J` is `J₀` with the following data replaced. The L-parameter, multisegment, tempered representation, multiset and coordinates become `O.φ`, `O.m`, `O.τ`, `O.Δ` and `O.coord`. The cuspidal label and its degree become `b` and the given degree identity, the packing becomes the one of step 4, and the dimensions and Weil representations become `c.X.dim` and `ρ`. The presentation data, the field coordinates, the Arthur parameter with its witness, the realization and the existence inputs are those of `J₀`. Hence `J.ψ = ψ` holds, `J.b = b` holds by definition, and the `FamilyProduct` of step 2 is `MixedComponentProducts.FamilyFirst A J`.

## The marked summand

`mixedComponentAuxiliaryFamilyOfSource` proves `MixedComponentAuxiliary.FamilyOfSource`. It is applied with `lem.inducing`, `lem.models`, `lem.cancel`, `starShape` and `lem.tensor`, the trace hypotheses of the statement, the condition `Q` and the supply of the first step. It returns a selection `A` and an input `J` with `Q A J`. It also returns a summand `s`, star data `X`, key data `T`, a marked summand `mark` at `⟨A.occ, s⟩`, a paired operator and an expansion `E`. Together with these come the identities for the factors, the multisegment `mark.hnt.m₀ = J.m`, the paired operator, the residual, the generator, the ordinary key and occurrence and the mark, and the block shape of `E.A` with respect to `ρ C.ρ`. These are the premises of `FamilyRealizations` at this datum. It gives `StarRefinedAt` for `mark.hnt` and the paired operator, and the good-type conclusion used below.

## Column and paths

`MixedLift.refinedAtSelected` is applied with `lem.one`, `lem.residual` and `lem.regular`, the identification of the paired operator, the hypothesis `PacketCoordinates.Normalized`, the multiplicity one `MixedComponentSelect.FamilySelected.once'` of the selected label and `StarRefinedAt`. It gives a column `StarColumn mark.hnt paired` and `StarPathsAt` for the maps of that column.

## Assembling the lift

The fields of `StarLiftC` are filled as follows.

- The keys `P.x` and `P.y` and the presentations `P.p` and `P.q` come from `MixedKeys.Pair`, with the counts `N` and `H'`, and `⟨A.occ, s⟩` is the occurrence. The key `z`, the presentation `h'` and its counts come from the hypotheses.
- The involution `dual` comes with its fixed-point hypothesis and the block equality.
- The star data, expansion, key data, marked summand, paired operator, column and paths come from the two preceding steps.
- The GL identification is `P.gl` and the types are `J.types`. The residual and generator identities come from the auxiliary construction. The degree is `P.degree` and the models are `D`.

For the last field, take facts `F` in good type. `FamilyRealizations` gives the second product relation for a distinct or shorter block, a comparison `U`, the branch factors `MixedBranch.Factors` and the table `MixedComponentBranch.FamilyTable`. The block shape of `E.A` is transported from `ρ` to the Weil representations `H.ρ` of the Jacquet basis along `H.m = c.X.dim` and `HEq H.ρ ρ`. `mixedComponentBranchFamily` proves `MixedComponentBranchFamilyStatement`. It is applied to the action `D.action mark.realizes F` with `lem.ambient`, `mixedComponentProductsFamily`, `mixedStandard`, `mixedInsertion`, `lem.split`, `lem.hatted`, `lem.block` and `lem.operators`. It gives `MixedCase.Same` at `⟨A.occ, s⟩`, which is the required field.
