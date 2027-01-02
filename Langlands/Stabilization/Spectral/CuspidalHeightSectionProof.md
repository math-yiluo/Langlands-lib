# Cuspidal inducing forms at every height

`cuspidalHeightSection` proves [CuspidalHeightSectionStatement](CuspidalHeightSection.md).
Write $P_J=M_J U_J$, let $j$ be the adelic Levi inclusion and set
$\psi=C_J\varphi$. For each height $b$, the section $u_b$ of $\psi$ is
cuspidal along $J$, belongs to `inducingForms` and satisfies

$$
  |u_b(j(m)k)|\le B \qquad (m\in M_J(\mathbb A_F)^1,\ k\in K).
$$

The bound may depend on the form and on $b$. Only the constant terms at
strictly lower indices must vanish. The proof allows $C_J\varphi=0$.

## Vanishing survives the height shift

`isAutomorphicOn_top_iff` expresses the automorphy hypothesis at the top
index. [Constant-term automorphy](../../Global/AdelicConstantTermAutomorphyProof.md)
then gives automorphy of $\psi$ on the parabolic quotient, in particular
left invariance under $U_J(\mathbb A_F)$. For $I<J$, [transitivity](../../Global/AdelicConstantTermTransitivity.md)
applied to the original continuous rational-invariant function gives
$C_I\psi=C_I\varphi=0$.

`isCuspidalAlong_heightSection` uses just this radical invariance and
cuspidality of $\psi$. Fix $g$ and choose the positive split point $a$
with character logarithm $b-H_J(g)$. Since `height_radical_mul` gives
$H_J(ng)=H_J(g)$ for $n\in U_I(\mathbb A_F)$, `heightSection_eq` uses
the same $a$ throughout the integral defining $C_Iu_b(g)$. Writing
$L_a\psi(x)=\psi(ax)$, one obtains

$$
  C_Iu_b(g)=\delta_{P_J}(a)^{-1/2} C_I(L_a\psi)(g)
           =\delta_{P_J}(a)^{-1/2} (C_I\psi)(ag)=0.
$$

The second equality uses the [commutation of plain translation and the
constant term](../../Global/AdelicConstantTermSplitComponent.md) for a
radical-invariant function.

## The bound and the inducing space

[`heightSectionAutomorphy`](HeightSectionAutomorphyProof.md) gives automorphy
of $u_b$. In `cusp_boundary_bound` the family supplies root reflection data
and the minimal torus comparison. Equality of the represented minimal
parabolics transports the Iwasawa hypothesis to the presentation used by
[`truncatedBoundary`](TruncatedBoundaryProof.md). For its threshold $c$,
enumerate the finite root set $J$ and choose $T=(|c|+1)\otimes\nu$.
Every $\beta\in J$ pairs with $\nu$ in a positive integer, so
$\beta(T)\ge |c|+1>c$. Relative truncation fixes $u_b$ by cuspidality.
Its pointwise boundary bound therefore applies to $u_b$ itself.

Finally, `heightSection_equivariant` gives split-component covariance.
By the [norm-one Levi criterion](../../Global/AdelicSquareIntegrableInducedNormOne.md),
`inducingForm_of_boundary_bound` need only prove integrability of
$(k,[m])\mapsto |u_b(j(m)k)|^2$ on $K\times (M_J(F)\backslash M_J(\mathbb A_F)^1)$.
Rational invariance lets this continuous square descend to the quotient.
The compact carries Haar probability and the norm-one quotient has
[finite volume](../../Global/AdelicFiniteVolumeProof.md) since the Levi is
connected reductive. The constant majorant $B^2$ gives integrability.
