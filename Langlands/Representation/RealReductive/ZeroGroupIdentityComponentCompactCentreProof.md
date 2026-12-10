# Compactness of the centre on the connected norm-one group

This gives the compactness hypothesis of `CompactCentreDerivedProductStatement`
on the identity component even when the norm-one group has several components.

The central split product sends every exponential to a pair whose first
coordinate lies in the identity component of the norm-one group. A central
element of that component commutes with the first coordinate and with the
central split factor. Differentiating this commutation identity along
one-parameter subgroups shows that the element commutes with the Lie algebra
in the ambient real algebra.

The Lie algebra is stable under the involution, so the Gram element
\(g^\dagger g\) also commutes with it. Its logarithm is self-adjoint and
commutes with the Lie algebra by `ParabolicPair.commute_logGram`. It therefore
lies in the split Lie algebra. The norm-one subgroup is stable under the
involution, so the exponential of the Gram logarithm lies in the norm-one
subgroup. The character equations of `SplitComponentProductStatement` force
the logarithm to vanish. Thus the closed centre lies in the preimage of the
maximal compact subgroup under the closed inclusion into the ambient group.

The same differentiation argument shows that central elements act trivially
on the Lie algebra. For a connected group this places every central element
in the compact Cartan subgroup.
