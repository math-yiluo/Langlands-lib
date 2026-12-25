# The component factor for the global twists: proof

`Langlands.Stabilization.Global.kappaOrders` proves
[`KappaOrdersStatement`](KappaOrders.md), the conjunction of `SplitGLKappa`,
`QuadraticGLKappa`, `EvenOrthogonalKappa` and `UnitaryKappa`, proved separately
as `splitGLKappa`, `quadraticGLKappa`, `evenOrthogonalKappa` and
`unitaryKappa`. Notation follows the statement page: $L$ is a
`TwistedMatrixLGroup W`, $e:D\simeq L.\mathrm{dual}$ is the given isomorphism,
`fixedG L` is the fixed centre $U$, `neutral` is the identity component and
$\kappa_G$ is `kappaG L`, the intersection of `neutral (fixedG L)` with the
centralizer of `L.twist`. Topologies are subspace topologies of
$\mathrm{GL}_n(\mathbb C)$, which is Hausdorff.

## The fixed centre from one lift of each element

Since the second coordinate of $(z,1)$ is trivial, $(z,1)$ commutes with
$x=(x_1,x_2)\in L$ exactly when $x_1z=zx_1$ (`mem_fixedG_iff`): $z\in U$ if and
only if $z\in L.\mathrm{dual}$ and $x_1z=zx_1$ for every $x\in L$.

Let $\mathrm{act}:W\to D\to D$ satisfy `HasLifts L e act`, so every $w$ has a lift
$(g_w,w)\in L$ with $g_w\,e(x)\,g_w^{-1}=e(\mathrm{act}_w x)$.

* (`exists_of_mem_fixedG`) If $z\in U$, put $y=e^{-1}(z)$. Since $(e(x),1)\in L$
  for $x\in D$, $y$ is central in $D$. Since $z$ commutes with $g_w$,
  $e(\mathrm{act}_wy)=g_wzg_w^{-1}=z=e(y)$, so $y$ is fixed by every
  $\mathrm{act}_w$.
* (`mem_fixedG_of_central`) Conversely let $y\in Z(D)$ be fixed by every
  $\mathrm{act}_w$, and let $x\in L$ lie over $w$. Then
  $x\,(g_w,w)^{-1}=(x_1g_w^{-1},1)\in L$, so $x_1=e(d)\,g_w$ for some $d\in D$.
  Hence $x_1e(y)x_1^{-1}=e(d)\,e(\mathrm{act}_wy)\,e(d)^{-1}=e(dyd^{-1})=e(y)$, and
  $e(y)\in U$.

So $U=e(Z)$ with $Z=\{y\in Z(D):\mathrm{act}_wy=y\ \forall w\}$. This is the
statement page's remark that one lift per element suffices, made precise:
the other lifts over $w$ are $e(d)g_w$.

## Finite fixed centres

A finite $T_1$ group is discrete, so its identity component is trivial
(`connectedComponentOfOne_eq_bot`, using `connectedComponent_eq_singleton`). Its
component order is therefore its order (`componentOrder_of_finite`, from
`Subgroup.index_bot`), and the identity component of a finite subgroup of
$\mathrm{GL}_n(\mathbb C)$ is trivial (`neutral_eq_bot`). If $Z$ is finite then
$U=e(Z)$ is finite (`finite_fixedG`), so `neutral (fixedG L)` is trivial,
$\kappa_G=1$ and its component order is $1$ (`kappa_of_finite`). These results
need no continuity of $e$.

* **Even orthogonal.** Here $D$ is `EvenOrthogonal.dual m` and
  $\mathrm{act}_w$ is `EvenOrthogonal.twist m η w`, so $Z$ is the set counted in
  [`EvenFixedCentreStatement`](EvenCentre.md). By the first assertion of
  `evenFixedCentre` it has two elements, so it is finite.
* **Unitary.** Here $D=\mathrm{GL}_N(\mathbb C)$ with $N>0$. Since $H$ has index
  two, $H\neq W$ (`exists_not_mem`). For $w_0\notin H$, `UnitaryExtension.action`
  at $w_0$ is $a=$ `UnitaryExtension.theta N`. By
  `Matrix.GeneralLinearGroup.center_eq_range_scalar` a central $y$ is a scalar
  $c\cdot I$. The pinned inverse transpose sends $c\cdot I$ to $c^{-1}\cdot I$
  (`theta_scalar`), so fixedness under $a$ gives $c^{-1}=c$, that is $c=\pm1$
  (`eq_one_or_eq_neg_one`). Thus $Z\subseteq\{I,-I\}$ is finite.

## Scalar fixed centres

The lemma `kappa_of_scalars` treats a homomorphism $S:\mathbb C^\times\to
\mathrm{GL}_n(\mathbb C)$ that is continuous and injective, has image $U$, and
satisfies $\mathrm{twist}\cdot S(c)\cdot\mathrm{twist}^{-1}=S(c^{-1})$:

1. $\mathbb C^\times$ is connected (Mathlib's instance
   `PathConnectedSpace ℂˣ`), so the range of $c\mapsto S(c)$ in the subspace $U$
   is connected and contains $1$. It therefore lies in the identity component,
   and `neutral (fixedG L)` is all of $U$.
2. $S(c)$ commutes with the twist if and only if $S(c^{-1})=S(c)$, that is
   $c=\pm1$ by injectivity. Hence $\kappa_G=\{S(1),S(-1)\}$.
3. $S(1)\ne S(-1)$ by injectivity, so $\kappa_G$ has two elements. Being
   finite, its component order is also $2$.

* **Split general linear.** $S(c)=e(c\cdot I_N)$. It is continuous because $e$
  is continuous and so is $c\mapsto c\cdot I_N$ (`continuous_scalar`), and it is
  injective because $N>0$ (`scalar_injective`). With trivial action $Z=Z(D)$, the
  scalars, so the image of $S$ is $U$. `HasTwist` and `theta_scalar` give
  $\mathrm{twist}\cdot S(c)\cdot\mathrm{twist}^{-1}=e(a(c\cdot I))=S(c^{-1})$.
* **Quadratic general linear.** $S(c)=e(c\cdot I_N,c\cdot I_N)$. A central
  $y=(y_1,y_2)$ of $\mathrm{GL}_N(\mathbb C)^2$ has central first coordinate, so
  $y_1=c\cdot I$. For $w_0\notin H$, fixedness under the interchange gives
  $y_2=y_1$. Conversely the diagonal scalars are central and fixed by both
  actions. Thus the image of $S$ is $U$. The twist
  $(x,y)\mapsto(a(y),a(x))$ sends $(c\cdot I,c\cdot I)$ to
  $(c^{-1}\cdot I,c^{-1}\cdot I)$.

The proofs use no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.
