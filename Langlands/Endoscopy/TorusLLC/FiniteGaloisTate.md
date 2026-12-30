# The finite Galois Weil pushout satisfies the Tate conditions

For a finite Galois extension $L/F$ of a $p$-adic field and an invariant
family satisfying relative class formation, `fundamental_isTateClass`
shows that a fundamental class in $H^2(\operatorname{Gal}(L/F),L^\times)$
satisfies all the subgroup conditions of `Tate.IsTateClass`.

Given a subgroup $H$, equip its fixed field with the induced algebra over
$\mathbb Q_p$. Galois correspondence identifies its relative Galois subgroup
with $H$. The theorem `InvariantFamily.relativeClassFormation_subgroupConditions`
gives vanishing of $H^1$, cardinality $|H|$ in degree two and generation by
the restricted class. Since the subgroup of integer multiples of this class
is the whole group, the formula for its cardinality gives order $|H|$.

`finiteGaloisTatePushout` applies this to the actual Weil projection attached
to an embedding of $p$-adic fields and the chosen lift to their algebraic
closures. It takes the inverse of geometric reciprocity on the kernel.
`finiteGaloisClass_eq_of_section` identifies the class of any normalized
section with the canonical Weil class. The latter is fundamental by
`FiniteGaloisTower.finiteGaloisClass_isFundamental`, using the proved
existence and uniqueness of geometric reciprocity and the relative
class formation and arithmetic normalization of `localInvariantFamily`.

`exists_finiteGaloisTatePushout` records the projection formula on field
elements and expresses each kernel element as the image of an element
of the extension Weil group, with kernel value the reciprocal of its
standalone reciprocity value. These follow from `finiteGaloisQuotient_apply`,
`finiteGaloisQuotientKernelEquiv` and `finiteGaloisKernelReciprocity_apply`.
