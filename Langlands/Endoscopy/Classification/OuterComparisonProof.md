# Calculation for the outer line cut

`OuterLine.outerComparison` proves
[`OuterComparisonStatement`](OuterComparison.md) for every field $F$ of
characteristic zero and all $a,u\in F^\times$. Write $J$ for `form F` and
$P$ for `point a u`.

## Tangent coordinates and moving determinants

`skew` checks $X^tJ+JX=0$ for `tangent` by matrix multiplication. In the
other direction `exhaust` reads the ten equations on and above the diagonal.
Four force the antidiagonal entries of $X$ to vanish since $2\ne0$.
The other six determine the remaining constrained entries from
$(X_{00},X_{11},X_{01},X_{02},X_{10},X_{20})=(h,d,x,y,z,t)$.

`tangent_action` verifies $PX=X'P$ entry by entry. The action fixes $h$,
negates $d$ and sends the remaining pairs to
$$
 (x,y)\longmapsto (ay/u,aux),\qquad
 (z,t)\longmapsto (ut/a,z/(au)).
$$
On the target, `target_action` gives the multipliers $a^2,a^{-2}$ on the
off-diagonal entries of a traceless matrix. For the first source pair,
`displacement_det` computes $1-(a/u)(au)=1-a^2$. Substitution of
$(a^{-1},u^{-1})$ gives $1-a^{-2}$ for the second. Including the factor
$1-(-1)$ from $d$, `moving` yields
$$
 \operatorname{sourceDet}(a,u)=2(1-a^2)(1-a^{-2})=2\operatorname{targetDet}(a).
$$
If $a^2\ne1$, `regular` shows that both target factors are nonzero.
For any real absolute value $v$, `half_ratio` uses multiplicativity and
cancels the positive square root of $v(\operatorname{targetDet}(a))$,
leaving $\sqrt{v(2)}$.

## Full determinant-one centralizer

Assume $a^2\ne1$. For a commuting determinant-one isometry $g$,
`centralizer_iff` first uses `centralizer` from
[OrderedOuterLine](OrderedOuterLine.md) to get block diagonality. The
outside entries have product one by the $(0,3)$ entry of $g^tJg=J$.
Write the middle block as $\left(\begin{smallmatrix}p&q\\s&t\end{smallmatrix}\right)$.
Expansion of $\det g$ along the first row and the $(1,2)$ entry of the
isometry equation respectively give
$$
 pt-qs=1,\qquad pt+qs=1.
$$
Subtraction and characteristic zero force $qs=0$. Commutation with the
reflection gives $us=q/u$ and $ut=pu$. Thus both off-diagonal entries
vanish and $t=p$, so $p^2=1$. Taking $z=g_{00}$ and $r=p$ as units gives
$g=\operatorname{diag}(z,r,r^{-1},z^{-1})$. Conversely `torus_form` and
`torus_det` give a determinant-one isometry for every such diagonal
matrix, and $r^{-1}=r$ ensures commutation by direct multiplication.

## Ordered coefficients

Cancel $\rho(b,v)$ in the single calibration ratio
$A=G(b,v)/L(b,v)=c_G/c_L$. Then $A L(a,u)=G(a,u)$. The restriction
formula uses triviality on $(1,r^2)$, so the source and ordered product
coefficients both scale by $k_L/k_G$. For the translated formula `on_line`
factors the point as $(z,1)^n(1,r^2)(a,u)$ and uses multiplicativity.
The reverse scale is $k_G/k_L$ on the ordered product, with the extra
factor $\rho(z,1)^n$ on the source. The two ordered product identities
cancel one row unit each. These identities hold for the given character
and arbitrary row units, independently of the regularity condition used
for the centralizer and the square-root ratio.
