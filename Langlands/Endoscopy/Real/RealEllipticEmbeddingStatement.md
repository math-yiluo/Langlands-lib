# Conjugacy of ordered elliptic rotations over the reals

The description around (5.2.2) of Kaletha–Mezo, arXiv:2605.06922v1, §5.2 uses conjugacy classes of embeddings inside a specified stable class. For the real even orthogonal setting of AGIKMS, arXiv:2410.13504v3, Appendix E.1, this module isolates the rational conjugacy calculation for the ordered plane model of `RealEllipticSignatureStatement`. It works on real points. It does not identify the stable class attached to a parameter, the generic embedding or the rigid cohomology invariant.

## Marking and rigidity

Let $e,f$ be isometric coordinate systems with signs $s,t$ on the same real orthogonal space $V$. The embedding $r_e$ transports coordinatewise rotations to $V$. An isometry $g$ intertwines the two embeddings if $g r_e(u)=r_f(u)g$ for every tuple of rotations $u$. This compares the homomorphisms with the same torus argument. Permutations of circles and inversions of the parameters are excluded from the intertwining relation.

`RealEllipticEmbeddingStatement` says that such an isometry forces $s=t$ and that there is a unique tuple $a$ of unit complex numbers for which

$$ f(gx)_i=a_i e(x)_i \qquad(x\in V).$$

This is a linear algebra statement derived from the action. Rotation by $-1$ in just one coordinate singles out that real plane as the minus eigenspace. Rotation by $i$ there makes the restricted intertwiner complex linear. Equality of the real bilinear forms then forces equality of signs and norm one for the multipliers. This file states that rigidity result.

## Consequences in the module

For equal signs, `transport` is the isometry $f^{-1}e$ and intertwines the actions. The full group acts on charts by precomposition with the inverse. Given rigidity, the centralizer in the full group is the rotation image, since the coordinate formula for a self-intertwiner is exactly rotation. In particular all centralizing elements have determinant one. Any two intertwiners differ by such an element, so all have determinant $\det(f^{-1}e)$.

Thus conjugacy by the full orthogonal group is equivalent to equality of signs, and special orthogonal conjugacy requires in addition that the relative determinant be one. The theorem `representatives` uses the two components of the real orthogonal group to give representatives $e$ and its conjugate by `epsilon` for fixed signs. Under rigidity `opposite` distinguishes them since `epsilon` has determinant $-1$.

For any fixed sign vector $b$, `relative_label` uses injectivity of `signLabel` to show that equality of the characters indexed by $s/b$ and $t/b$ detects full orthogonal conjugacy, conditional on rigidity. The label alone forgets the orientation distinction just described.
