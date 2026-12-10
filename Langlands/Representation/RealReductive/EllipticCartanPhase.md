# Compactness and root characters of an elliptic Cartan

Let \(H\) be the Cartan subgroup in \(^{0}G\) associated to an elliptic Cartan subalgebra \(\mathfrak h\) of an inner-type real reductive group, and let \(K\) be the maximal compact subgroup defined by the Cartan involution. This module proves \(H=H\cap K\) and compactness of \(H\). The polar decomposition in `CartanSubgroupPolar` writes an element as \(t\exp X\) with \(t\in H\cap K\) and \(X\in\mathfrak h\cap\mathfrak p\cap{}^{0}\mathfrak g\). By `inf_pSpace_eq_lieSplitComponent`, this vector lies in the split centre \(\mathfrak a_G\). The intersection \(\mathfrak a_G\cap{}^{0}\mathfrak g\) is zero by `ZeroGroupLieAlgebra`, so the element equals \(t\). Compactness follows from `isCompact_cartanCompactPart`.

The root character of `InvariantIntegral` is a continuous determinant character by `continuous_cartanRootCharacter`. Its norm is therefore bounded on \(H\). Applying the bound to powers gives norm at most one at each point. Applying it also to the inverse gives equality by multiplicativity. The proof applies to the determinant character for any real-linear weight, including when its weight space is zero.

The homomorphism `cartanRootCharacterCircle` regards this character as a map to the complex unit circle. Its complex-valued coercion is the given determinant character.
