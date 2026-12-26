# Proof of the marked same-type branch with component-tempered input

`mixedComponentBranchFamily` proves `MixedComponentBranchFamilyStatement`. Besides the hypotheses of the statement, the proof uses the theorems `mixedAction` (with `mixedHead`, `mixedRealization`, `mixedAubert`, `finiteActionOrder` and `actsOfALIR`), `mixedTable`, `jacquetCriterion`, `jacquetWord`, and `mixedLabelFamily` with the results that `MixedLabelFamilyStatement` assumes: `mixedReplacement`, `mixedCharacterFamily`, `mixedTailFamily`, `mixedEnlargementFamily`, `mixedNeighbors`, `mixedPoints`, `hntRuns`, `mixedOccurrence`, `mixedGap`, `mixedEndpoint` and `mixedDescent`. Below, `G` is the given `FamilyTable` and `D` the given `Factors`.

**The two lines.** If `c.mark.ρ = M.b`, then `c.X.block = C.ρ`. Indeed, by `c.mark.ordinary.marked` and `c.blocks.gl` the matrix constituents of the Weil representation of `c.mark.ordinary` at `c.mark.ρ` form the singleton `{c.blocks.basis c.X.block}`; at `b = M.b` they form `{c.blocks.basis C.ρ}` by `basis.line.source`; and `c.blocks.basis` is injective. Next, `basis.ρ C.ρ` is trivial on `SL₂` by `basis.second`. Writing a point of the norm diagonal as the product of its Weil coordinate and its `SL₂` coordinate shows that `wdWeil` of this representation is its composite with the first inclusion. This turns `basis.line.target` into the line hypothesis of `MixedMarkedSplitStatement` for the same representatives `basis.ρ`.

**The split comparison.** Apply the hypothesis `MixedMarkedSplitStatement` with the hatted, block shape and `GL` operator statements. Its inputs are the parity, field automorphism, additive character and correspondence data of `D`, the representatives `basis.ρ`, the block shape hypothesis, `G.inverse` and the coefficient fields `D.zero`, `D.singleton`, `D.whole` and `D.plus`. It gives the family `Y` with its diagonal and normalizations, the element `s`, the pairing at `y`, the equation `T.move s = p.component p.flipAll` and the inverse of the ambient duality at the marked label. Hence `T.move.symm (p.component p.flipAll) = s`, and `G.erase` becomes `A.U.erase s = e (h.places (.inr (G.good,false)))`.

**The two endpoints.** `G.inverse₀`, the field `label` of the selection and injectivity of `I.P.dual` show that `A.J.residual` of the inducing label is `I.F.quotient sel.j`. By `G.family` this is `A.F.quotient sel.j`. Let `tgt` be the class in `(B.P y).group` of the ambient image of the marked label. By `G.read` and the inverse above, `I.run.U.symm tgt` is the class of the marked label in `(B.P x).group`. The hypothesis `MixedComponentProductsFamilyStatement` takes the standard and insertion statements, the first implication above, the first product model, `G.amb` and the second product model. Its second conjunct gives `MixedMarked.Embeds` for the ambient Jacquet table at `tgt` whenever `c.X.block ≠ C.ρ ∨ c.X.D.b < C.d`.

**The two words.** Write `Z` for the table spectrum `I.T.spectrum`. By the field `positive` of the selection and `G.family`, the word `MixedTail.word Z C` at the swapped occurrence is the single class `src` of `A.F.quotient sel.j` with coefficient $(m-1)!$, where $m$ is `C.m`. This coefficient is nonzero. For the second word, the embedding unpacks to the hypotheses of `JacquetWordStatement`, and `2 ≤ C.d` holds by `C.hd`. The second conjunct of `jacquetWord`, applied to the permutation and the Aubert derivative relations carried by `Embeds`, shows that the word at the dual occurrence of the ambient Jacquet mark has a nonzero coefficient at `tgt`.

**The heads.** `mixedAction` applied to `A`, the marked occurrence, `sel.j` and the residual identification gives an index `b₀`. With it the ambient image of the marked label equals `A.V.quotient (L.matchOcc ⟨sel.j,b₀⟩)`. `mixedTable` takes `G.good`, `G.one`, `A.inner`, `G.diff`, `G.keep`, `G.added`, `G.cover₀` and `G.cover`. It gives four facts:

- an occurrence is determined by a head at a given class;
- on the two parameters, every constituent of the image of `I.L` is tempered or a head;
- the generator value at `(c.X.block,c.X.D.b)` of the ambient occurrences equals the packet sign at the coordinate `h.places (.inr (G.good,false))`;
- for each `a : L.Occ`, the parameter of the ambient occurrence is that of the residual one plus two copies of `(c.X.block,c.X.D.b)`, with the same generator values on the old parameter.

**The label calculation.** These facts fill `MixedLabel.FamilyData` for `σ = I.swap.occ`, `σ' = I.E.occ sel.j` and `τ = G.ext.occ (L.matchOcc ⟨sel.j,b₀⟩)`. The Jacquet mark is the one that `JacquetAmbientStatement` gives for `G.amb`. The fields are as follows:

- the derivative criterion is `jacquetCriterion` with `I.T.top`;
- the parameter values come from `I.swap.values` and `I.swap.param`;
- self-duality is a hypothesis of the statement, and the tail data are `I.base` and `G.enlarged`;
- the heads are those of the residual and ambient families at `src` and `tgt`, which are not tempered by the fields `positive` of `A.F` and `A.V`;
- the two words are those above;
- the parameter and generator relations come from `mixedTable` at `b₀`;
- the comparison at the top is `G.top`, for coincident labels with `C.t ≤ c.X.D.b`.

`mixedLabelFamily` then gives `MixedShift.Data` `M` with `M.dual = dual`, `M.S = Z.system` and `M.τ` heterogeneously equal to `τ`. Transport along `M.S = Z.system` gives labels in `M.S` of the occurrences of `z`, with the same generator values, such that the label of `L.matchOcc ⟨sel.j,b₀⟩` is `M.τ`.

**Assembly.** `MixedCase.Same` is built from the split data, `i₀ = sel.j` with the residual identification, the coordinate `h.places (.inr (G.good,false))` with its erasure, `M`, its duality and the transported labels. The value field is the sign equality of `mixedTable` followed by the transport. For `identify`, take an index `b` whose ambient quotient equals the ambient image of the marked label. Injectivity of the ambient quotient family (`A.V.distinct`) gives `L.matchOcc ⟨sel.j,b⟩ = L.matchOcc ⟨sel.j,b₀⟩`, where the label is `M.τ`.
