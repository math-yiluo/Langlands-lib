# The unipotent orbit chart in a twisted Levi: proof

`Langlands.Endoscopy.Weighted.Unramified.raoLeviStatement` proves
[`RaoLeviStatement`](RaoLevi.md), the chart used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5. It is
`raoLeviStatement_of_exponential` applied to `raoExponential`, the proof
of [`RaoExponentialStatement`](RaoExponential.md) in
`Langlands.Endoscopy.Weighted.RaoExponentialProof`. The reduction
`raoLeviStatement_of_exponential` shows that `RaoExponentialStatement`
implies `RaoLeviStatement`. It uses nothing about the exponential except the
clauses of that statement.

Fix the data of the statement: a radical orbit $R$ with group $R.G$ and
cocharacter $R.\chi$, a smooth affine group $G_0$ with cocharacter $\chi$, an
injective linear map $i:F^\alpha\to\operatorname{Lie}(G_0)$ into the
positive weights, a homomorphism $k:G_0\to R.G$ landing in the Levi and
commuting with the torus points $R.a(b)$, a parabolic chart $P$ of twisted
spaces $B$ over $G$ and $C$ over $M$, a topological isomorphism
$f:G_0(F)\to M$, a closed embedding $j:R.G(F)\to G$ with
$P.i(f(q))=j(k(q))$, and a base point $o$ whose image $P.j(o)$ has equal left
and right actions of $j(R.G(F))$, with $P.U=j(U_{R.\chi}(F))$.

Apply `RaoExponentialStatement` to $\chi$ and $i$. It gives a closed
embedding $E:F^\alpha\to G_0(F)$ such that $E(x)$ is the only exponential of
$i(x)$, $E(-x)=E(x)^{-1}$, and for every matrix representation $\rho$ of $G_0$
of size $n$ the matrix $\rho(E(x))-1$ has $n$-th power zero.

## The radical and its measure

Since $j$ is injective and $P.U$ is the image of the rational unipotent
points, `Subgroup.equivMapOfInjective` and `MulEquiv.subgroupCongr` give a
group isomorphism $s:U_{R.\chi}(F)\to P.U$ with $s(n)=j(n)$. It is a
homeomorphism: $n\mapsto j(n)$ is an embedding, so $s$ is continuous, and the
composite of $s^{-1}$ with that embedding is the inclusion of $P.U$ in $G$, so
$s^{-1}$ is continuous. The measure $du$ is the image of $P.du$ under
$s^{-1}$. It is a Haar measure by `ContinuousMulEquiv.isHaarMeasure_map`. The
unipotent points form a closed subgroup of the locally compact, second
countable group $R.G(F)$
(`BruhatTits.DynamicUnipotentContainment.isClosed_unipotentPoints`), so $du$
is σ-finite. It is carried to $P.du$ by $s$ because
$s_*(s^{-1}_*P.du)=P.du$ (`MeasurableEquiv.map_map_symm`).

For the commutation clause write a point of $M$ as $f(q)$. Then
$P.i(f(q))=j(k(q))$, and $j$ maps the commuting pair $R.a(b)$, $k(q)$ to a
commuting pair.

## The exponential chart and compatibility

The chart is $\zeta(x)=k(E(x))$, which lies in the Levi by hypothesis. The
exponential clause is the uniqueness clause of $E$ read at $g=E(x)$.

Compatibility of $\zeta(x)$ comes from
`RadicalOrbit.compatible_of_isNilpotent`. For a Levi point $\xi$ commuting
with every $R.a(b)$, let $g=\xi^{-1}$ and suppose the adjoint matrix of $g$
in the finite Lie coordinates of $R.G$ is unipotent. Then $\xi$ is
compatible:

- `smul_mem_radicalSpace` shows that a rational Levi point preserves
  `radicalSpace`. Representability of the centralizer lifts the point to its
  representing scheme. The private lemma `differential_inclusion'`, a copy of
  the private lemma `differential_inclusion` of the Library's proof of
  [`RadicalChangeStatement`](RadicalChangeProof.md), identifies the action
  of the lift on the Lie algebra of the represented radical with the
  adjoint action of $g$ under the inclusion.
- So $\operatorname{Ad}(g)$ restricts to an endomorphism $U$ of
  `radicalSpace`. The iterates $(U-1)^m v$ are the iterates of
  $y\mapsto g\cdot y-y$ on $v$. `coord_iterate_smul_sub` computes the
  coordinates of these iterates as $(\operatorname{Ad}(g)-1)^m$ applied to
  the coordinate vector of $v$, by induction from `coord_smul` of
  `Langlands.Endoscopy.LieKernel.OrbitMeasuresProof`. A nilpotent matrix
  therefore makes $U-1$ nilpotent.

The adjoint representation of $R.G$ on its finite Lie coordinates,
restricted along $k$, is a matrix representation $\rho$ of $G_0$ of size
$n=\dim_F\operatorname{Lie}(R.G)$. By `MatrixRepresentation.rationalMatrix_restrict`,
$\rho(q)=\operatorname{Ad}(k(q))$. The matrix clause of $E$ at $-x$ gives
$(\rho(E(-x))-1)^n=0$. Since $E(-x)=E(x)^{-1}$ and $k$ preserves inverses,
this is the unipotence of the adjoint matrix of $\zeta(x)^{-1}$. The torus
points commute with $\zeta(x)$ by the commutation hypothesis on $k$.

## The closed product embedding

The right action of $C$ at $o$ is a continuous open bijection, hence a
homeomorphism $M\to Y$; likewise the right action of $B$ at $P.j(o)$ is a
homeomorphism $h_B:G\to X$. So $x\mapsto C.\mathrm{right}(o,f(E(x)))$ is a
closed embedding, and its product with $s$ is a closed embedding
$F^\alpha\times U_{R.\chi}(F)\to Y\times P.U$. The chart `P.product`,
$(y,u)\mapsto B.\mathrm{right}(P.j(y),u)$, is a closed embedding. By the
right-action clause of $P$, $P.i(f(q))=j(k(q))$ and
$B.\mathrm{right}(p,xy)=B.\mathrm{right}(B.\mathrm{right}(p,x),y)$, the
composite equals $h_B\circ j\circ\bigl((x,n)\mapsto\zeta(x)n\bigr)$. Removing
the homeomorphism $h_B$ and then the closed embedding $j$
(`IsClosedEmbedding.of_comp_iff`) shows that $(x,n)\mapsto\zeta(x)n$ is a
closed embedding.

## The orbit points

Let $\xi(x)=C.\mathrm{right}(o,f(E(x)))$. The clause
$P.j(\xi(x))=B.\mathrm{right}(P.j(o),j(\zeta(x)))$ is the right-action
clause of $P$ with $P.i(f(q))=j(k(q))$.

The map $P.j$ is injective: `P.product` is injective, and $P.j(y)$ is its
value at $(y,1)$. With the left- and right-action clauses of $P$ and the
hypothesis on $P.j(o)$, this gives $C.\mathrm{left}(m,o)=C.\mathrm{right}(o,m)$
for every $m\in M$.

Now let $X_0$ have exponential $p$ and $q^{-1}\cdot X_0=i(x)$.
`exponentialNaturality` shows that $q^{-1}\cdot X_0$ has exponential
$q^{-1}pq$, so $E(x)=q^{-1}pq$ by uniqueness. Write
$C.\mathrm{conj}(x,p)=C.\mathrm{right}(C.\mathrm{left}(x^{-1},p),x)$. The
equality $C.\mathrm{left}(m,o)=C.\mathrm{right}(o,m)$, the commutation of the
left and right actions, and $C.\mathrm{right}(p,xy)=C.\mathrm{right}(C.\mathrm{right}(p,x),y)$
then give
$$
\xi(x)=C.\mathrm{right}\bigl(o,f(q)^{-1}f(p)f(q)\bigr)
=C.\mathrm{conj}\bigl(f(q),C.\mathrm{right}(o,f(p))\bigr).
$$
