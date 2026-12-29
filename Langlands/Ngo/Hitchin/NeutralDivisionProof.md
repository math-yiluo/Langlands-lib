# Division of sections with neutral reduction

`Langlands.Ngo.Hitchin.neutralDivision` proves
[`NeutralDivisionStatement`](NeutralDivision.md). Let $H$ be a smooth affine
commutative group scheme over a Henselian local ring $R$ with algebraically
closed residue field $k$. Write $D$ for the kernel of reduction from $H(R)$
to the component group of the special fibre. The evaluation assertion gives
the last condition of [`HasTameSheet`](TameSheetLoop.md) once the section
evaluation is known to be equivariant and the period is invertible in $k$.

## Taking roots in the kernel

By `reductionComponent_ker`, every $x\in D$ is the image of a section $x_0$
of the relative identity component $H^\circ$ chosen by `NeutralModel.ofSmooth`.
For $n$ invertible in $R$, `NormLifting.smooth_of_nsmul` applied with the
identity as the second map proves smoothness of $[n]$ on $H$. Compose the
open inclusion $H^\circ\to H$ with $[n]$ and factor the composite through
$H^\circ$. The resulting endomorphism is smooth and surjective by
`NeutralModel.factor_smooth` and `NeutralModel.factor_surjective`.

The pullback of this endomorphism along $x_0$ is a smooth surjection onto
$\operatorname{Spec} R$. Its closed fibre has a $k$-point by
`SpaceFamily.exists_lift_of_surjective`. Henselian lifting extends that point
to a section. Projecting to $H^\circ$ and then mapping into $H$ gives
$y\in D$. The factorization identity and `NormLifting.comp_nsmul_id` give
$y^n=x$. This proves `exists_root_of_reduction_one`.

## Evaluating characters

Every homomorphism $f:H(R)\to\mathbb Z$ vanishes on $D$. Indeed, one of
$|f(x)|+1$ and $|f(x)|+2$ is nonzero in $k$, hence a unit in $R$. Taking a
root in $D$ shows that this integer divides $f(x)$, forcing $f(x)=0$.
For each $z\in M$ apply this argument to the order of $\mathrm{ev}(-)(z)$.
The order is zero, written as $1$ in `Multiplicative ℤ`, so
`tameOrder_one_iff` realizes each value as an integral unit.

Now take the given period $n$ of $s$. Its image in $k$ is nonzero, so we
can choose $y\in D$ with $y^n=x$. Let $p(z)$ be the leading coefficient of
$\mathrm{ev}(y)(z)$. Equivariance and `tame_rotation` give $p(sz)=p(z)$
since the order of the value at $y$ is zero. Thus

$$
 p(z)^n=p\left(\sum_{i=0}^{n-1}s^i z\right).
$$

If $z$ represents torsion in $M/(s-1)M$, the sum vanishes by
`cyclicSum_zero_iff`, making the right side one. The left side is the
leading coefficient of $\mathrm{ev}(x)(z)$, which equals the residue of
its integral unit by `tame_integral_spec`. This proves both conditions in
`tameNeutral`.
