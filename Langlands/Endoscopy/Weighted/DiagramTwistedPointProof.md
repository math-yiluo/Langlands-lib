# The tame point of the twisted hyperspecial coset: proof

`Langlands.Endoscopy.Weighted.diagramTwistedPoint` proves
[`DiagramTwistedPointStatement`](DiagramTwistedPoint.md). It introduces the
let-bound algebra $K=F^{\rm sep}$ and the affineness instance of $G$ supplied
by `D.redG`. Then it applies `DiagramTwistedPointProof.exists_point`, which
states the same result with $K$ written out as
`CommAlgCat.of F (SeparableClosure F)`.

Notation: $\delta$ is the geometric origin, acting on $G(K)$ by $\theta$
(`O.action`). The point $x\in G(K)$ is the coordinate of the rational
integral origin $o=x\delta$, which acts by $\beta$ (`O.originAction`). The
point $\rho\in S(K)$ is the given torsion point, $s:S\to G$ the torus of the
integral pair with automorphism $\beta_S$ (`P.β`), and $\eta=s(\rho)\delta$. The proof builds the
`HyperspecialTwistData` with origin $o$, base $\eta$ and automorphism
$\alpha=\operatorname{Int}(y)\circ\beta$ for a rational integral point $y$
found below. It then checks the remaining fields of `DiagramTwistedPoint`.

## The rational coordinate and the action of $\eta$

The field `A.integral` of the torsion point, applied to $x$ (which lies in
the unramified unit and is rational for the cocycle), gives $y\in G(F)$ in
the integral points of $M$ with $s(\rho)=y\,x$ in $G(K)$. By
`TwistedSpace.mul_left`, $\eta=y\cdot o$. So $\eta$ lies in the rational
coset of $o$, and also in its unit because $y$ is integral.

Set $\alpha=$ `Aut.of (O.originAut.asIso ≪≫ D.G.innerIso y)`. The lemma
`action_coordinate` shows that moving a rational origin by a rational point
$h$ composes its automorphism with $\operatorname{Int}(h)$ on $K$-points. The
pullback of the section $h$ to $K$ is `twistRationalMap F G h`, and
`TwistedSpace.ad_left` computes the action of the moved point. Applied to
$o$ and $y$, it shows that $\operatorname{ad}(\eta)$ acts on $G(K)$ as
$\alpha$. By `TwistedSpace.ad_left` again,
$\alpha(g)=s(\rho)\,\theta(g)\,s(\rho)^{-1}$ for $g\in G(K)$.

## Torsion in the holomorph

`O.tame` gives $n>0$ prime to $p$ with $\theta^n=1$. `A.tame` gives $r>0$
prime to $p$ with $\rho^r=1$. Set $m=nr$, which is positive and prime to $p$.

The lemmas `points_comp`, `points_id` and `points_pow` say that composites,
identities and powers of automorphisms act on points accordingly. Hence
`pow_eq_one_of_points` turns $\theta^n=1$ into
$\operatorname{ad}(\delta)^n=1$ in `MulAut (G(K))`.

The coordinate $c$ of $\eta$ at $\delta$ in the holomorph
$G(K)\rtimes\operatorname{Aut}(G(K))$ is $(s(\rho),\operatorname{ad}\delta)$,
because the chart at $\delta$ is a bijection. Let $T_r\subseteq G(K)$ be the
image under $s$ of the $r$-torsion of $S(K)$. It contains $s(\rho)$. The
field `P.restrict` gives $\theta\circ s=s\circ\beta_S$, and $\beta_S$ commutes
with $r$-th powers, so $\operatorname{ad}(\delta)$ preserves $T_r$. Induction
on $k$ gives $c^k=(g_k,\operatorname{ad}(\delta)^k)$ with $g_k\in T_r$. Then
$c^n=(g_n,1)$, and $c^{nr}=(g_n^r,1)=1$ because $S(K)$ is commutative. This
is the `torsion` field.

## The power of $\alpha$

`adjointHom` is the homomorphism from the holomorph to `MulAut G` sending
$(a,\varphi)$ to $\operatorname{Int}(a)\circ\varphi$. It sends $c$ to
$\operatorname{ad}(\eta)$, so $\operatorname{ad}(\eta)^m=1$.

`hom_ext_sepClosure` says that two homomorphisms from a smooth group scheme
over $F$ to an affine one agree when they agree on $K$-points. After base
change to $K$, the source is smooth over a separably closed field and so
reduced. Its rational points are dense by
[`hasDenseRationalPoints_of_smooth_of_isSepClosed`](../../AlgebraicGeometry/PointTopology/SmoothSeparablyClosedDensity.md),
and [`hom_ext_of_denseRationalPoints`](../../AlgebraicGeometry/PointTopology/RationalDensityExt.md)
gives the equality over $K$. The coefficient equivalence `baseChangeCoeffEquiv`
translates the hypothesis on points. Pullback along the faithfully flat,
quasi-compact, surjective map $\operatorname{Spec}K\to\operatorname{Spec}F$
is faithful, which descends the equality to $F$. The group $G$ is smooth and
affine, so `aut_pow_eq_one` turns $\operatorname{ad}(\eta)^m=1$ into
$\alpha^m=1$.

## Integrality and restriction to $S$

Write $y$ as the image of an integral section $t$ of the model $M$. The field
`O.integral` extends $\beta$ to an isomorphism $f$ of $M$. Conjugation by $t$
on the model extends $\operatorname{Int}(y)$, by `baseChange_innerIso_hom`
and `innerIso_hom_comp`. The composite of $f$ and this conjugation is an
isomorphism of $M$ extending $\alpha$. This is the `integral` field.

For `restrict`, the group $S$ is smooth because it is a maximal torus
(`P.maxS`). So `hom_ext_sepClosure` reduces $\alpha\circ s=s\circ\beta_S$ to
$K$-points. There
$\alpha(s(z))=s(\rho)\,s(\beta_S z)\,s(\rho)^{-1}=s(\beta_S z)$, since $s$ is a
homomorphism and $S(K)$ is commutative.

## The transform by the neutral point

Let $g=\mathrm{incl}(i(p(g_0)))\in G(K)$, where $g_0\in C(K)$ is `P.g₀`; in
Lean this is the image under the chain `D.p ≫ D.i ≫ D.incl`, which applies $p$
first and the inclusion $\mathrm{incl}$ of the neutral fixed group last. The
composite ending in $\mathrm{incl}$ is fixed by $\theta$ (`D.neutral.comp_eq`),
so $\theta(g)=g$.
The chart formula `TwistedSpace.conj_chart` with
`TraceFormula.twistedConj_apply` gives
$\operatorname{conj}(g^{-1})(\eta)=(g\,s(\rho)\,\theta(g)^{-1})\delta
=(g\,s(\rho)\,g^{-1})\delta$.

The field `P.conjG` says that the conjugation $c_P$ followed by $t:T\to G$
equals $s$ followed by the inner automorphism of the section
`sectionOver K g`. The lemma `conj_points` turns such an identity into an
identity of coefficient points:
$t(c_P(z))=g'\,s(z)\,g'^{-1}$, where $g'$ is the coefficient point of the
section. The lemma `DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver` shows $g'=g$, and `LeviExtension.map_map` composes
the induced maps on rational points. Since $\nu=c_P(\rho)$
(`A.transform`), $\operatorname{conj}(g^{-1})(\eta)=t(\nu)\delta$.

## The connected fixed group and its model

With $\alpha^m=1$, $m>0$ prime to $p$ and the group bound,
[`primeToFixed`](PrimeToFixedProof.md) supplies a neutral fixed group
$i:E\to G$ of $\alpha$ and shows that $E$ is connected reductive.
[`integralFixed`](IntegralFixedProof.md), which also uses the integral
extension of $\alpha$, gives an integral model $N$ of $E$. This model is
reductive, has a closed-subgroup map to $M$ over $i$, and has integral
points equal to the preimage of those of $M$.
[`geometricFixedCoset`](GeometricFixedCosetProof.md) gives the same
preimage property for the unramified units. Together these are
`IsIntersectedModel i N M`.
