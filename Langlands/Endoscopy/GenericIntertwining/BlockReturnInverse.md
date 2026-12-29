# Returning along the inverse block permutation

Use irreducible tempered general linear blocks over a $p$-adic field. We
derive the inverse at zero of the corrected operator of `BlockRegularCorrection`
from the normalized cocycle and the inversion factors, in the framework
of AGIKMS v3 §1.7 and §§2.1–2.4. The statement concerns maps between the
two induced representations with the same Levi subgroup.

After `fromPermuted`, applying `toPermuted` returns the standard model
section. Translation, tensor reindexing and the standard model equivalence
are all bijective. The definition `regularReturn` first uses `toPermuted`
for $w$, then the corrected operator for the inverse permutation at the
permuted parameter, and finally `toPermuted` for $w^{-1}$.
`undoPermutation` identifies the standard target indexed by $w^{-1}w$
with the original one by the equality $w^{-1}w=1$.

For a permutation equal to one, the empty inversion product and the
identity formula for the normalized numerator give `jacquetValue_one`.
Applying the cocycle in `BlockJacquetCocycle` and undoing the final indexing
therefore gives the identity on each induced vector at zero. The formulas
`regularDirect_apply` and `regularReturn_apply` transport this calculation
through the two models. This gives `regularReturn_left`. Surjectivity of
the forward map gives `regularReturn_right`. The argument uses the inverse
permutation on the blocks and makes no assumption that the two Weyl lifts
are inverse group elements.
