# Twisted point of a semilinear similitude

Write $J$ for a Frobenius extension with automorphism $\tau$, $V=J\otimes_{\mathbf Q} A$ and $H$ for the scalar extension of the Harris alternating form. A `PeriodOperator` is an additive bijection $f$ of $V$ that is $\tau$-semilinear, commutes with the left $A$-action, and satisfies

$$m H(fx,fy)=\tau H(x,y)$$

for a specified $m\in J^\times$. The definition records the data needed to recover an entry in the local similitude group with the convention of `virtualPhi`.

Tensor induction gives $f(x)=(\tau\otimes 1)(x)u$ for $u=f(1)$. Since coefficient change is surjective and $f$ is bijective, right multiplication by $u$ is bijective, so $u$ is a unit. The form commutes with coefficient change by its formula on simple tensors. Applying the adjoint rule `harrisHodgePELFormBaseChange_right` and nondegeneracy gives $u\sigma(u)=m^{-1}$ for the scalar-extended involution $\sigma$. Thus `PeriodOperator.point` is the inverse of $(u,m^{-1})$. Its multiplier is $m$, and `point_phi` recovers the original operator from this point.
