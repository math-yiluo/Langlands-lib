# Normalized constant terms of auxiliary tests

`Langlands.Endoscopy.SimultaneousTransfer.auxiliaryTest` proves
[`AuxiliaryTestStatement`](AuxiliaryLevi.md). For the two central extensions
$J\to H$ and $N\to M$ over the nonarchimedean local field $F$, write $\pi$
and $\pi_M$ for the projections on rational points. Let $j_1$ and $j$ be the
upstairs and downstairs Levi embeddings of twisted spaces. For $u$ in the
downstairs radical $U$, let $u_1$ be its image under `L.radical`. Use $K$
and the two Haar measures from the downstairs chart.

`AuxiliaryLevi.constantTest` sends an [auxiliary test](Stable.md) $f$ for
$J$ to the function on the upstairs Levi given by

$$
 (Cf)(y)=r(\pi_M y)\int_{U\times K} f(a(y,u,k))\,du\,dk,\qquad
 a(y,u,k)=\widetilde k^{-1}\bigl(j_1(y)\cdot u_1\bigr)\widetilde k.
$$

Here $r$ is the downstairs chart's `root`, the dot denotes the twisted
right action, and $\widetilde k$ is any lift of $k$. The expression $a$
is `AuxiliaryLevi.argument`, defined using the supplied action through
lifts. `constant_eq` is the formula for `AuxiliaryLevi.constant` in this
notation. We prove that $C$ is the unique complex linear map to the Levi
test space with this formula when the central characters agree under the
specified identification of tori.

## Joint continuity and a uniform support bound

The projection $\pi$ is continuous on rational points, and the given
`Auxiliary.Action` makes it open and surjective. Thus $\pi\times\mathrm{id}$
is an open quotient map. Pulling the action back along this map gives
$(x,p)\mapsto x^{-1}p\varphi(x)$, which is continuous by the topological
group operations and continuity of the upstairs automorphism $\varphi$.
Continuity descends by the quotient property
(`Auxiliary.Action.continuous_uncurry`). Composing with the radical lift
and the upstairs parabolic chart gives `continuous_argument` without
choosing a continuous section of $\pi$.

The intertwining of the automorphisms gives `Auxiliary.project_right`.
Together with compatibility of both Levi embeddings and the radical
lift with projection, this gives `project_argument`,

$$
 \pi(a(y,u,k))=k^{-1}\bigl(j(\pi_M y)\cdot u\bigr)k.
$$

Choose a compact $R\subseteq H(F)$ containing the projection of every
point where $f$ is nonzero. Take $Q$ to be `L.down.chart.conjPreimage R`,
the set of pairs $(m,u)$ with $j(m)\cdot u$ in the image of $K\times R$
under $(k,p)\mapsto kpk^{-1}$ in the twisted space. That image is compact,
and its preimage $Q$ is compact by the downstairs parabolic closed
embedding, as proved in [ParabolicTest](ParabolicTest.md). A nonzero
integrand forces $(\pi_M y,u)\in Q$ by `ParabolicChart.mem_conjPreimage`.
Thus `compact_bounds` supplies two compact sets

$$
 D=\operatorname{pr}_1 Q,\qquad W=\operatorname{pr}_2 Q\times K.
$$

If $\pi_M y\notin D$, the whole integrand vanishes, giving
`projected_support`. For every $y$ the integrand vanishes outside $W$.
It is continuous there and on all of $U\times K$. The subgroups inherit
second countability from $H(F)$, so the product Borel structure suffices
for `Continuous.integrable_of_hasCompactSupport` to give
`integrable_constant` for the product of Haar measures.

## Local constancy, central character and linearity

Write $g(y,z)=f(a(y,u,k))$ for $z=(u,k)$. This is jointly locally
constant. Fix $y_0$. Near each $(y_0,z)$ with $z\in W$, both $g(y',z')$
and $g(y_0,z')$ equal $g(y_0,z)$. Compactness of $W$ gives one
neighborhood of $y_0$ on which $g(y',-)=g(y_0,-)$ throughout $W$, by
`IsCompact.eventually_forall_of_forall_eventually`. Outside $W$ both
functions vanish. The helper `locallyConstant_family` proves this equality
of functions locally. Since $r\circ\pi_M$ is locally constant as well,
`isLocallyConstant_constant` follows by multiplying it by the integral.

For a point $c$ of the Levi central torus, let $c'$ be the corresponding
point of the ambient central torus. Write $i_M,i$ for the two central
inclusions. The commuting square on rational points
(`chart_i_includeCenter`), the left equivariance of $j_1$, and commutation
of the left and right actions move $i_M(c)$ through the parabolic chart.
[Lifted conjugation commutes with central translation](StableCovariance.md),
so `argument_translate` gives
$a(i_M(c)y,u,k)=i(c')a(y,u,k)$. Also $\pi_M(i_M(c))=1$ by the kernel
condition. The factor $r(\pi_M y)$ is unchanged, and the integrand acquires
the scalar $\chi_J(c')^{-1}=\chi_N(c)^{-1}$ by `SameCharacter`.
Pulling it out of the integral proves `constant_translate`.

These three test properties put $Cf$ in the required submodule. Additivity
uses `integral_add` for the two integrable functions, and homogeneity uses
`integral_const_mul`. The evaluation law `constantTest_apply` holds by
definition. Evaluating on every $f$ and $y$ determines the map by
extensionality. This construction uses no compatibility of orbital
measures or comparison of orbital integrals.
