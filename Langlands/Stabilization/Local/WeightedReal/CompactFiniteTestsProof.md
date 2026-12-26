# Approximation by compact-finite tests

`compactFiniteTests_density` proves `CompactFiniteTestsStatement` of
`Langlands.Stabilization.Local.WeightedReal.CompactFiniteTests`. That
statement isolates the test space argument behind the passage from
$K$-finite functions to the full compact smooth test space in Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2, §§2.7, 5.2 and
5.4, and in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. I, V.1.2. The proof averages translates of a test against
the representative weights of the compact group, and separates points in
the locally convex topology of tests by the Hahn–Banach theorem.

Notation. $D(M)$ is `ManifoldTestFunction 𝓘(ℝ, E) M` with the topology
`testTopology E M`: the infimum of the real locally convex vector
topologies for which extension by zero from every open chart is
continuous. The action is $r_k(x)=a(x,j(k))$ with $a$ smooth, $j$
continuous, $r_1=\mathrm{id}$ and $r_l\circ r_k=r_{kl}$. Fix $f\in D(M)$
and put
$$
 g_k(x)=f(r_k(x)),\qquad S=r\bigl(K\times\operatorname{tsupp} f\bigr),
 \qquad F(x,n)=f(a(x,n)),
$$
so that $g_k(x)=F(x,j(k))$ and $F$ is smooth on $M\times N$. Let $\mu$ be
the Haar measure of $K$ for the Borel σ-algebra.

The statement has three parts, treated in this order: the support control
for one $f$, density of `compactFiniteTests E r`, and unique continuous
extension of continuous linear forms.

## Support control

`approx_orbit` proves the first conjunct for every $f$.

*Compactness of $S$.* The map $(k,x)\mapsto r_k(x)=a(x,j(k))$ is continuous
on $K\times M$, and $S$ is the image of the compact set
$K\times\operatorname{tsupp} f$.

*Supports of the translates.* If $g_k(x)\neq0$ then $r_k(x)\in\operatorname{supp}f$ and
$x=r_{k^{-1}}(r_k(x))\in S$, because $r_{k^{-1}}\circ r_k=r_{kk^{-1}}=r_1$.
As $S$ is closed, $\operatorname{tsupp} g_k\subseteq S$ for every $k$; each
$g_k$ is smooth as the composite of $F$ with $x\mapsto(x,j(k))$, so
$g_k\in D(M)$, and $g_1=f$.

*Averages.* For $c\in C(K,\mathbb C)$ put
$$
 A(c)(x)=\int_K c(k)\,g_k(x)\,d\mu(k).
$$
`Langlands.Analysis.contMDiff_boundarylessWeightedIntegral`, applied to the
kernel $F$, the weight $c$ and the parameter map $j$, shows that $A(c)$ is
smooth. It vanishes off $S$, since all $g_k$ do, so
$\operatorname{tsupp}A(c)\subseteq S$ and $A(c)\in D(M)$. Linearity of the
integral makes $A$ a complex linear map $C(K,\mathbb C)\to D(M)$.

*Finite translates.* Left invariance of $\mu$ gives, with the substitution
$l\mapsto k^{-1}l$,
$$
 A(c)(r_k(x))=\int_K c(l)\,f(r_{kl}(x))\,d\mu(l)
 =\int_K c(k^{-1}l)\,g_l(x)\,d\mu(l)=A(\lambda_kc)(x),
$$
where $\lambda_kc(l)=c(k^{-1}l)$ is `CompactRepresentativeWeights.leftRegular`.
If $c$ lies in `CompactRepresentativeWeights.finiteWeights`, the span of
its left translates (`FiniteVectors.orbitSpan`) is finite dimensional, so
its image under $A$, viewed in the functions on $M$, is a finitely
generated subspace containing all the functions $x\mapsto A(c)(r_k(x))$.
Hence $A(c)$ belongs to `compactFiniteTests E r` and is supported in $S$.

It remains to show that $f=g_1$ lies in the closure of
$\{A(c): c\in\texttt{finiteWeights}\}$. This is the approximation proved in
the next two sections; it gives the first conjunct by monotonicity of the
closure.

## Pairing with a continuous linear form

`weak_average` proves: for every continuous complex linear form $\ell$ on
$D(M)$, the function $k\mapsto\ell(g_k)$ is continuous and
$$
 \ell(A(c))=\int_K c(k)\,\ell(g_k)\,d\mu(k)\qquad (c\in C(K,\mathbb C)).
$$

*Reduction to charts.* `exists_height_cutoff_on` of
`Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof`, applied
on $M$, gives $u\in D(M)$ equal to one on
$S$. Take a smooth partition of unity $(\rho_i)$ on $M$ subordinate to the
chart sources (`SmoothPartitionOfUnity.exists_isSubordinate`). By local
finiteness only a finite set $J$ of indices has $\operatorname{supp}\rho_i$
meeting the compact $S$. With $t_i=u\rho_i$, every $v\in D(M)$ supported in
$S$ satisfies $v=\sum_{i\in J}t_iv$, so
$\ell(v)=\sum_{i\in J}\ell(t_iv)$ (`testProd` is the pointwise product).
Each $g_k$ and $A(c)$ is supported in $S$, so it suffices to prove both
assertions for $v\mapsto\ell(t\,v)$ with $t\in D(M)$ supported in one chart
source; this is `chart_weak`.

*One chart.* Let $e$ be the extended chart at $x$, $\operatorname{tsupp}t$
inside its source, and $L=e(\operatorname{tsupp}t)$, a compact subset of
the chart target. Let $w$ be the chart representative of $t$
(`ManifoldTestFunction.toChartTest`), supported in $L$. The coordinate
functions
$$
 \Phi_k(y)=w(y)\,g_k(e^{-1}(y))=w(y)\,F(e^{-1}(y),j(k))
$$
are supported in $L$ and, by `lift_product`, extension by zero of
$\Phi_k$ from the open chart is $t\,g_k$. The form
$T=\ell\circ(\text{extension from the open chart})$ is continuous by
`continuous_extend_chart`.

*Joint smoothness in the test variable.* `chart_family` shows that for every
$c\in C(K,\mathbb C)$ the family $c(k)\Phi_k(y)$ is a
`Langlands.Analysis.SmoothCompactFamily`: each member is smooth and every
iterated derivative in $y$ is jointly continuous in $(k,y)$. The criterion
`family_of_local` reduces this to a local representation
$c(k)\Phi_k(y)=G(b(k),y)$ near each point, with $b$ continuous and $G$
globally smooth; continuity of the derivatives then follows from
`Langlands.Analysis.continuous_iteratedFDeriv_snd`. Off
$\operatorname{tsupp}w$ the family vanishes locally and $G=0$ works. At a
point $(k_0,y_0)$ with $y_0\in\operatorname{tsupp}w$, use a chart $d$ of
$N$ at $j(k_0)$ and $b(k)=(c(k),d(j(k)))$. The function
$(z,p,y)\mapsto z\,w(y)\,F(e^{-1}(y),d^{-1}(p))$ is smooth on the product of
the two chart targets, and `Langlands.Analysis.exists_contDiff_cutoff_smul`
multiplies it by a cutoff equal to one near $(b(k_0),y_0)$ to give a
globally smooth $G$ with the required local agreement.

*Continuity and the integral.* For $c=1$ the family $\Phi$ gives a map
$k\mapsto\varphi_k$ into the tests supported in $L$, which is continuous by
`Langlands.Analysis.continuous_structureMapCLM_family` (each derivative map
is continuous); composing with the continuous inclusion into the chart
test space and with $T$ gives continuity of $k\mapsto\ell(t\,g_k)$. For
general $c$, `Langlands.Analysis.contDiff_integral_family` makes
$\psi(y)=\int_K c(k)\Phi_k(y)\,d\mu(k)=w(y)A(c)(e^{-1}(y))$ a test supported
in $L$, whose extension is $t\,A(c)$, and
`Langlands.Analysis.map_integral_family` commutes $T$ with the integral:
$$
 \ell(t\,A(c))=T(\psi)=\int_K c(k)\,T(\varphi_k)\,d\mu(k)
 =\int_K c(k)\,\ell(t\,g_k)\,d\mu(k).
$$
Summing over the finitely many $i\in J$ (each integrand is continuous on
the compact group, hence integrable) gives the two assertions of
`weak_average`.

## Density

*Complex scalars.* `testTopology` is defined with real scalars.
`continuous_complex_const` shows that multiplication by a fixed
$c\in\mathbb C$ is continuous: the topology induced along it is again a
real locally convex vector topology, and its composite with a chart
extension restricted to tests with a fixed compact support is the chart
extension after multiplication by $c$ there. Writing
$cv=(\operatorname{Re}c)v+(\operatorname{Im}c)(iv)$,
`continuous_complex_smul` gives joint continuity of complex scalar
multiplication, so $D(M)$ is a complex topological vector space.

*Separation.* `closure_of_weak_average` shows that $g_1$ lies in the
closure of $A(\texttt{finiteWeights})$. Let $W$ be the closure of this
complex subspace. If $g_1\notin W$, complex Hahn–Banach separation of a
point from a closed convex set (`RCLike.geometric_hahn_banach_closed_point`)
gives a continuous complex linear form $L$ and a real $b$ with
$\operatorname{Re}L<b$ on $W$ and $b<\operatorname{Re}L(g_1)$. Then $L$
vanishes on $W$: if $L(z)\neq0$ for some $z\in W$, the vector
$((b+1)/L(z))\,z\in W$ has $\operatorname{Re}L=b+1$. By the pairing
identity, the continuous function $\phi(k)=L(g_k)$ satisfies
$\int_K c\,\phi\,d\mu=L(A(c))=0$ for every $c$ in `finiteWeights`, so
`Langlands.Analysis.CompactHeightAverage.eq_of_finiteWeights` (finite
left-translation weights detect continuous functions on $K$) gives
$\phi=0$. In particular $L(g_1)=0$, while $0\in W$ gives
$0<b<\operatorname{Re}L(g_1)=0$, a contradiction.

With the previous sections this proves that $f$ lies in the closure of the
compact-finite tests supported in $S$, which is the first conjunct.
Density of `compactFiniteTests E r` follows at once, since this set is
contained in the submodule.

## Unique extension of continuous linear forms

`extend_dense` treats any complex vector space $V$ with an additive group
topology and continuous complex scalar multiplication, and a dense
submodule $V_0$. Give $V$ the right uniformity of its additive group, so
that the inclusion $V_0\to V$ is uniform inducing with dense range. A
continuous linear form $\ell$ on $V_0$ is uniformly continuous, and Mathlib's
`ContinuousLinearMap.extend` extends it to a continuous linear form on $V$
because $\mathbb C$ is complete; `ContinuousLinearMap.extend_eq` gives
agreement on $V_0$ and `ContinuousLinearMap.extend_unique` uniqueness among
continuous linear forms agreeing on $V_0$. Applied to $V=D(M)$ with the
structures above (`testTopology_addGroup`, `continuous_complex_smul`) and
$V_0$ the compact-finite tests, this is the third conjunct.

## Hypotheses

The main theorem assumes exactly the hypotheses of
`CompactFiniteTestsStatement`. Second countability and the Hausdorff
property of $M$ are used for the cutoff `exists_height_cutoff_on` and the
smooth partition of unity; second countability of $K$ is used by the
parameter integrals of `Langlands.Analysis.DistributionFamilyIntegral`;
compactness and the Hausdorff property of $K$ give the finite Haar measure
and the separation by representative weights. The model $𝓘(ℝ,E)$ has no
boundary, as `contMDiff_boundarylessWeightedIntegral` requires.
