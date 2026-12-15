# Tame fixed lines on the support of central weights

`HasKPLiftedSupport` requires the lifted level to be compact open and every admissible isotypic model along the coordinate embedding to have a nonzero fixed vector. Existence of a model is a separate issue. For a genuine discrete summand at a tame place, `KPTraceCoverData.tameModel` supplies one.

`HasKPSectorWeights.liftedSupport` applies to a coordinate with `HasKPTameModel` where the original factor is left invariant under the lifted level. If a model had zero fixed space, its fixed space would have dimension zero. Then `HasKPSectorWeights.zero_of_no_fixed` would force the weight to vanish. Thus every summand with nonzero weight has lifted support there.

`HasKPLiftedSupport.transport` pulls back the representation along a topological group isomorphism respecting the embeddings. It uses `IsKPL2RightTranslationIsotypic.comp_group` and identifies the fixed spaces via `fixedVectors_comp_mulEquiv`. Applying this to `traceLocalHomeomorph` and the model from `exists_tameTraceModel` proves `KPTraceCoverData.hasTameLine_of_liftedSupport`. Indeed, the twisted model's nonzero fixed space has dimension one by the dimension implication in that existence theorem. Composing with `outsideLine_of_tame` also gives `OutsideLine` in the restricted product coordinates.
