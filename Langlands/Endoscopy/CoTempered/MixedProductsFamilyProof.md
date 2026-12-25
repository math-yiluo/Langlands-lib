# Identifying the endpoints of the two negative inductions in a fixed family

The theorem `mixedProductsFamily` proves [`MixedProductsFamilyStatement`](MixedProductsFamily.md), the two `MixedMarked.Embeds` relations used in the Jacquet calculation of AGIKMS §7.6, pp. 132–137, when the inducing occurrence is selected inside a family closed under full derivatives (`MixedSelect.FamilyInput` and `MixedSelect.FamilySelected`). Both relations come from one argument, the private lemma `markProduct`. It turns product coordinates (`JacquetProduct`) and an injective intertwiner into an `Embeds` relation.

Of the selection data the proof uses only the Jacquet run `I.run`, the head action `I.source`, the swapped occurrence `I.swap`, the standard quotients `I.F.quotient`, the inverse comparison `I.inverse` and the selected label `A.label`.

## The common argument

`markProduct` pulls the injection back to the tower along the group equivalence `large`. It then composes the result with the two representation equivalences `first` and `full`, which identify the starting representation and the full ordered induction. The composite is an injective intertwiner from the irreducible $\pi$ into the induction of `JacquetWord.product`. The product coordinates supply the bound, finite length and readings. The Jacquet run gives the Aubert relation `JacquetRun.commute` at every length at least $2$. Since $d\ge2$ (`StarChain.hd`), this covers the lengths $e\ge d$ that the relation requires. Applying the permutation to the two inverse image equalities gives the marked classes.

## The inducing member

The packing data `MixedStandard.Packing` of the smaller marked member contains a nonzero intertwiner from the inducing member into the induction of the negative word. It is injective because the inducing member is irreducible. `JacquetHead.preimage` identifies the inverse image of the swapped occurrence with the original inducing class. The inverse comparison `MixedSelect.FamilyInput.inverse` together with the selected label `MixedSelect.FamilySelected.label` identifies the smaller endpoint. `markProduct` applied to the coordinates in `FamilyFirst` gives the first relation.

## The ambient member

Assume that the distinguished block has a different label or length less than $d$. Then `FamilySecond` gives an insertion model and its product coordinates. For the source class use `JacquetHead.preimage` with the assignment at the matched occurrence, and preservation of labels under the summand bijection.

Next one needs the bound `JacquetInsertion.Below`: every retained segment of the smaller member on the line of its label `M.b` has lower endpoint strictly below $(d-1)/2$. The multiplicity of the negative word vanishes after its last step. With this, `Transpositions.embedding` uses the transpositions of negative factors and the maximality condition in the packing data. It embeds the inducing member into the induction of the negative segments, and it shows that the multiplicities decrease. `Residual.reduced` then shows that no exponent $t\ge0$ satisfies the residual condition. From this `smallStarts` puts the retained segments below the threshold. Adjoining the doubled translates preserves this bound by `JacquetInsertion.below_hnt_of_short`. That lemma needs the marked label to differ from the selected label, or the block length to be less than $d$. The hypothesis that equal labels force the distinguished block to have label `C.ρ` turns the assumption on the block into this condition.

`MixedStandardStatement` identifies the multiset removed from the marked standard module. Regroup the doubled translates on the large side by `JacquetSegments.hnt`. Rewrite the smaller marked standard module using the equalities of factors, residual member, line and retained multiset. `MixedInsertionStatement` then gives the required injection. Apply `markProduct` to this injection and the specified inverse image of the ambient target.
