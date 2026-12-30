# The Tate class on the prescribed intermediate field

Let $F$ be a p-adic field and $E/F$ a finite Galois subextension of its
algebraic closure. The map `padicQuotient` restricts the Weil projection to
$E$. Since restriction commutes with the inclusion of $E$, the kernel consists
of precisely the elements whose projection fixes $E$ pointwise.
`padicKernelInclusion` is the identity on underlying Weil elements, with
codomain the subgroup in the reciprocity family. Composing it with geometric
reciprocity gives `padicKernelMap`. Its surjectivity follows from
`isWeilReciprocity_padic` and `padicKernelInclusion_surjective`.

The comparison uses `exists_finiteGaloisTatePushout`, which gives a Tate
class for inverse reciprocity with a chosen embedding of the abstract
extension. The automorphism `intermediateClosureCorrection` carries that
embedding to the inclusion of $E$. Conjugating the Weil group by this
automorphism identifies the two quotient maps, giving
`padicQuotient_surjective`. On the kernel the corrected Weil map is exactly
`intermediateWeilEquiv` on underlying elements. The definition of the
common-closure family uses its inverse, so the new kernel map returns the
inverse of the old value.

`TatePushout.conj_of_inverse` now yields `padicKernelMap_conj`, equivariance
under conjugation. For every normalized section, the class of its factor set
pushed along `padicKernelMap` satisfies the Tate conditions by
`TatePushout.tate_of_inverse`. This gives `padicKernelMap_isTateClass`.
The sign change preserves the order and generation of each restricted class.
