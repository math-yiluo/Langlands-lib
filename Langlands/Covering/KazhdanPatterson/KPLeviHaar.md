# Diagonal moduli of covered relative radicals

The relative standard radical for \(I\) inside \(M_K\) has allowed
entries \((a,b)\) in the same \(K\)-block with the \(I\)-block of \(a\)
strictly before that of \(b\). Intersecting the target radical with
the conjugated source parabolic imposes one further condition. For
the permutation \(w\), the \(I\)-block of \(w^{-1}a\) must be at or
before the \(I\)-block of \(w^{-1}b\). These membership criteria follow
from the block matrix zero conditions and the formula for entries
under conjugation by a permutation matrix.

For a subgroup of a canonically split radical, `kpProjectedRadicalEquiv`
identifies that subgroup with its projected image in the upper
unitriangular group. The equivalence is induced by projection and the
continuous radical section. It transports the normalizer action to
conjugation on the linear image. If the projecting element is
diagonal \(\operatorname{diag}(t)\), each allowed entry is scaled by
\(t_a/t_b\). `kpClosedNormalizerCharacter_eq_entryProduct` applies
`pattern_mulEquivHaarChar` to give the product of those normalized
absolute values. The relative standard radical formula is a
specialization. For a normalizer element in the central kernel, the
conjugation equivalence is the identity and the character is one.
