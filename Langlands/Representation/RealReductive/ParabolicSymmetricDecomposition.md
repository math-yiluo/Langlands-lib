# Symmetric directions in a parabolic decomposition

Let $P$ be a parabolic pair in a real reductive group. Write $\mathfrak m$ for the Lie algebra of the norm-one Levi, $\mathfrak a$ for the split part, and $\mathfrak n$ for the nilradical. The subspace $\mathfrak p$ consists of vectors fixed by the adjoint involution $\dagger$.

`zeroLeviSplitEquiv` is the addition map from $\mathfrak m\times\mathfrak a$ to the Levi Lie algebra. The split projection recovers the second coordinate by `mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero`. Subtracting this projection gives the first coordinate by `sub_splitProj_mem_zeroLeviLieAlgebra`.

`leviNilradicalDecomposition` in `ParabolicDiscriminant` now gives coordinates $X+(Y+H)+Z^\dagger$ on the whole Lie algebra, where $X,Z\in\mathfrak n$, $Y\in\mathfrak m$ and $H\in\mathfrak a$. Taking the adjoint exchanges $X$ and $Z$, sends $Y$ to $Y^\dagger$, and fixes $H$. Coordinate uniqueness therefore identifies the symmetric subspace with the image of

$$ (X,Y,H)\longmapsto X+(Y+H)+X^\dagger,\qquad Y\in\mathfrak p_M. $$

This linear equivalence is `symmetricParabolicEquiv`. The dimension formulas `finrank_parabolic_lieAlgebra` and `finrank_parabolic_pSpace` count two copies of the nilradical in the full Lie algebra and one in the symmetric subspace.
