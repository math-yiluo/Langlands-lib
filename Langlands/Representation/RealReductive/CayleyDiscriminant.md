# The discriminant in the quadratic coordinate of a Cayley pair

The identity in `exists_cayley_discriminant` is the invariant-polynomial step in the denominator calculation of `CayleySignedDenominatorStatement`. Let $s$ fix $U$ under the adjoint action. Suppose $[U,T]=V$, $[U,V]=T$, and $K(Y)$ commutes with $U$. Evaluate the Weyl discriminant at

$$s\exp\big(K(Y)+(T+V)/2+q(T-V)/2\big).$$

This is real analytic in $(Y,q)$. Indeed, `weylDiscriminantNumerator_apply` expresses the discriminant as a polynomial divided by a power of the determinant of left multiplication, which never vanishes at a unit. The algebra exponential is analytic.

For $t>0$, conjugate by $\exp((\log t)U)$. This fixes $s$ and acts on $K(Y),T+V,T-V$ by the scalars $1,t,t^{-1}$ by `adjoint_exp_smul_of_lie_eq_smul`. At $q=t^2$ the new exponent is $K(Y)+tT$, and at $q=-t^2$ it is $K(Y)+tV$. The discriminant is invariant under this conjugation by `weylDiscriminant_conj`. For each fixed $Y$, both equalities extend to all real $t$ by analytic uniqueness on the real line. This also handles the two signs on the elliptic axis without requiring real conjugacy between them.
