# Polynomial bounds from θ-stable Cartans

`RealReductiveGroup.regularCartanPart` is the set of regular elements of the ambient group $G$ whose adjoint action fixes every vector in a specified Lie subalgebra $\mathfrak t$. For $^0G=G$ and $\mathfrak t$ Cartan, this is the regular part of the Cartan subgroup written on $G$. This auxiliary set combines the pointwise condition in `cartanSubgroup` with `IsRegular`.

## Finite reduction

`isCartanSubalgebra_fixedSubalgebra_of_innerType_via_tangent` shows that for an inner-type group the fixed Lie algebra of every regular element is Cartan. In exponential coordinates, regularity implies Harish-Chandra regularity by `isHarishChandraRegular_of_isRegular`. Apply `realAdjointFixedSubalgebra_cartan_of_isHarishChandraRegular` with Haar measure for the Borel structure on $G$. The inverse exponential chart Lie equivalence takes the tangent fixed algebra to `fixedSubalgebra`, since tangent conjugation in these coordinates is the adjoint action. Mapping the Cartan subalgebra by this equivalence proves the claim.

With the additional hypothesis $^0G=G$, `exists_finset_regularCartanPart` gives a finite set of θ-stable Cartans and $L>0$. Each regular $g$ has a conjugate $a=xgx^{-1}$ in the regular part of one of them with
$$
  1+\sigma(a)\le L(1+\sigma(g)),
$$
where $\sigma$ is `cartanLength`. The finite family comes from `exists_finset_cartanSubalgebra_conj` in `CartanFrameCompact`, followed by θ-stable conjugation of each representative using `exists_thetaStableCartan_conj`. Apply this conjugacy result to the fixed algebra of $g$. Conjugation preserves regularity and transports its pointwise fixed vectors. Since $a$ belongs to the corresponding Cartan subgroup of $^0G$, `exists_cartanLength_le_mul_cartanLength_conj` compares its length to that of $x^{-1}ax=g$.

## Transfer of bounds

`exists_polynomialBound_of_thetaStableCartan` applies to a real-valued function $F$ invariant under conjugation on regular elements. Suppose on the regular part of each θ-stable Cartan there is a bound $F(g)\le c(1+\sigma(g))^d$ with nonnegative real $c,d$ depending on the Cartan. Sum the coefficients and exponents over the finite family to obtain $C,D$. Since $1+\sigma(a)\ge1$, the bound at the conjugate is at most $C(1+\sigma(a))^D$. Invariance and the length comparison now give the uniform bound $C L^D(1+\sigma(g))^D$ for all regular $g$. This transfer is an internal consequence of the finite reduction above.
