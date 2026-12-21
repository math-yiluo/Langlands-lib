# Two projections in unramified descent

`DescentFibreStatement` isolates the comparison of coefficients for a pair
of complementary Levi spaces in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.4.1, formulas (1) and (2) on p. 1181
and the proposition on p. 1182. This is a derived formulation of the
counting argument. Compare the projection and kernel calculation in vol. 1,
II.1.14, pp. 234–237, especially (4)–(6), where one intermediate Levi
is fixed. Here both intermediate translates vary.

## Centres and supports

Fix a Levi $M$ with an elliptic endoscopic datum $M'$. Let $Z$ be the
full fixed centre of the dual of $M'$, and $T$ its identity component,
identified with the connected fixed centre on the twisted side. Use
multiplicative notation. Intersect the dual centres of the ambient group
$G$ and intermediate Levis $L,R$ with $T$, giving $A,B,C$ respectively.
The theorem takes these as abstract subgroups with the geometric hypotheses

$$
 A\le B\cap C,\qquad BC=T,\qquad [B\cap C:A]<\infty.
$$

The first condition is written as containment in the kernel of
`descentProjection`, the product of the quotient maps. The last two are
the centre conditions for a complementary pair. The theorem gives
surjectivity, the kernel, and the formula on representatives for the map
$q:T/A\to T/B\times T/C$ induced by this projection.

For finite supports $X\subset T/B$ and $Y\subset T/C$, write $q(t)=(x,y)$.
The theorem constructs $U=q^{-1}(X\times Y)$ with
$|U|=|X||Y|[B\cap C:A]$. The application uses supports of contributing
endoscopic translates. Their geometric identification is separate from
this calculation.

Write $D_t,F_x,H_y\le Z$ for the full fixed centres of the translated
endoscopic groups for $G,L,R$. Put $J_T=J\cap T$ for a subgroup of $Z$.
On the specified supports require $A\le (D_t)_T$, $B\le (F_x)_T$,
$C\le (H_y)_T$, $D_t\le F_x\cap H_y$ and $D_t T=Z$. The last condition
is the fixed-centre product for the endoscopic Levi pair. The result is

$$
 [(D_t)_T:A]\,[F_x\cap H_y:D_t]
   =[B\cap C:A]\,[(F_x)_T:B]\,[(H_y)_T:C].
$$

The equalities use `Subgroup.relIndex`, with zero for an infinite index.
Only the index counting the fibre is required to be finite in the abstract
statement.

## The descent identity

`sumTranslates A U D` sums a function over $U$ with coefficient
$i_G(t)=[(D_t)_T:A]^{-1}$. This is the connected-centre formula of
`LeviCoefficientStatement` for compatible elliptic data. Use the analogous
$i_L(x),i_R(y)$ on $X,Y$. The four measured spaces in the statement are
the split components of $G,M,L,R$. Assume `DescentComplementary` for them.
Use `Weighted.descentD` for $d=d_M^G(L,R)$ and `Weighted.descentE` for the
stable coefficient $e_t=d/[F_x\cap H_y:D_t]$. For arbitrary complex
functions $f,g$ the conclusion reads

$$
 \sum_{t\in U} i_G(t)e_t f(x)g(y)
 = d\left(\sum_{x\in X}i_L(x)f(x)\right)
     \left(\sum_{y\in Y}i_R(y)g(y)\right).
$$

Thus the comparison applies at each regular parameter of the stable
weighted characters. This module states the identity for one pair of
intermediate Levis. It does not assume the equality of weighted characters
for arbitrary sets of weights.
