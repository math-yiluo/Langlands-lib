# A single exceptional tensor image for a prescribed infinite factor

`KPThetaFixedInfiniteFactorImageReduction` states the implication
\[
 \texttt{KPExceptionalGlobalKernelKFiniteStatement}\ \Longrightarrow
 \texttt{KPEisensteinContinuationKFiniteStatement}\ \Longrightarrow
 \texttt{KPThetaFixedInfiniteFactorImageStatement}.
\]
`kpThetaFixedInfiniteFactorImage_of_inputs` proves it at the same universe as all
three assertions. This is a deduction from the compact-finite long intertwiner
comparison and the local expansion of sections.

For the adelic data and exceptional residue of the conclusion, fix the finite set
\(S\) containing the places dividing \(n\), the realizations \(R_i\) for \(i\in S\),
and the infinite factor \(a\). There is **one** linear map from the tensor product
of the intertwiner images of the \(R_i\) into functions on the cover. Its values
lie in the span of residues of compact-finite sections. It intertwines each local
cover with right translation and its range contains the residues of all such
sections with factor \(a\) fixed on the right by the lifted level away from \(S\).
Here the level condition is on the sections. The argument does not use the tame
Whittaker rank assumption in the conclusion's hypotheses.

## Proof

1. If the section space is zero, use the zero map. Otherwise `exists_star` gives
   one equivariant change of realization for the compact-finite sections. In this
   model every section under consideration still has factor \(a\) on restricted
   families and retains its right invariance.
2. At every finite place outside \(S\) the place is tame, and each local lifted
   level embeds in the level away from \(S\). `tame_swap` gives the local exchange
   identity. Thus `star_line` applies `slots_line` to exchange the entire outside
   argument between any two evaluations. This includes the infinite places by the
   common factor property.
3. At \(i\in S\), `selected_expansion` gives the evaluation model with the
   prescribed principal series. `principal_quotient` corestricts the intertwiner
   of \(R_i\) to its image. This is an equivariant surjection with kernel equal
   to that of the intertwiner. `star_image` applies `exists_tensor_image` to the
   mixed identity of step 2. By `starModel_action`, the remaining hypotheses
   concern linear families in the original section space intertwining the local
   principal series with right translation. Finite-place translations preserve
   the section space because their infinite projection is trivial.
4. Restrict the residue to this space, using its additivity and homogeneity there.
   For every such local family, `exists_longMap_kFinite` with the covolume-one
   adelic measure gives a linear long intertwiner with the same kernel as the
   residue on sections, using the two stated inputs. `longMap_eq_zero_kFinite`
   annihilates the image under the family of each vector killed by the local
   intertwiner. The kernel comparison now gives the required vanishing for the
   residue. Its right translation law follows from
   `kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one`.

The tensor descent therefore works for every section in the family at once.
The representation on each tensor factor is identified with the corresponding
slot action by `kpRealizationTensorRep_eq_slotRep`.
