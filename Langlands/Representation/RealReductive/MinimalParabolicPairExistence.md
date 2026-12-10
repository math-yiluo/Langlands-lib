# Existence of a minimal parabolic pair

`exists_minimalParabolicPair` constructs a parabolic pair with maximal
abelian split part in the dagger-fixed subspace of the real Lie algebra.
The maximum is taken in the order of subspaces. Such a maximal subspace
exists by finite-dimensionality. A dagger-fixed element commuting with
it can be adjoined while preserving the defining conditions, so it
already belongs to the subspace.

`ParabolicPair.isMinimal_iff_isMinimalParabolicPair` identifies this
condition with minimality for the smooth compact picture. It passes
between an ambient element with its Lie algebra membership proof and a
Lie algebra element, reversing the commutation equation.

The positive involution trace form makes each adjoint operator of the
split part on the ambient real algebra symmetric. These operators
commute, and their simultaneous eigenspaces span the ambient algebra.
There are finitely many nonzero weight spaces by independence and
finite-dimensionality. Each corresponding weight is a linear form,
as is seen by applying the adjoint action to a nonzero vector in that
weight space. A split element outside the kernels of all the nonzero
weights has zero eigenspace equal to the simultaneous zero weight
space. Its centralizer in the Lie algebra therefore agrees with that
of the split part.

The mathematical construction is the simultaneous eigenspace argument
for a maximal abelian subspace of the symmetric part in Wallach,
*Real Reductive Groups I* (1988), §2.1.6, printed pp. 44–45, with the
parabolic attached to the resulting splitting in §2.2.1, p. 48.

For a minimal pair, `ParabolicPair.zeroLeviSubgroup_eq_inf_maximalCompact`
identifies \(M\) with the intersection of \(K\) and the centralizer of the
split component. The logarithm of the positive factor of an element of
the centralizer commutes with the split part and is fixed by the
involution. Maximality places that logarithm in the split part, where it
equals the split coordinate. The coordinate vanishes on \(M\), so the
positive factor is the identity. Conversely, every continuous real
character of the centralizer has square one on its compact part. The
compactness result follows from closedness of the centralizer and
compactness of \(K\). The group factorization used here is the
factorization \(Z_G(A)=MA\) of Wallach, §2.2.2, p. 48.
