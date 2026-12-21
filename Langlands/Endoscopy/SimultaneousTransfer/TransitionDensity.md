# Density of paired strongly regular points

`Langlands.Endoscopy.SimultaneousTransfer.transitionDensity` proves
`TransitionDensityStatement` from [TransitionOrbit](TransitionOrbit.md).
Let $F$ be a nonarchimedean local field of characteristic zero. Take two
[auxiliary extensions](Auxiliary.md) with projections $\pi_E:J\to H$ and
$\pi_B:V\to K$ and twists $\varphi,\theta,\psi,\sigma$ on $J,H,V,K$,
respectively. The [change of chart](Transition.md) is $e(h)=i(h)a$ for a
group isomorphism $i:H\simeq K$ and $a\in K(F)$.

A pair $p\in J(F)$, $q\in V(F)$ of strongly regular points belongs to
`ChartIso.paired` if $e(\pi_E(p))=\pi_B(q)$ and $\pi_E(p)$ is strongly
regular for $\theta$. The theorem says that each projection of this
relation contains a dense open set in the corresponding upstairs
[regular subtype](Source.md). The proof obtains partners by taking images
of dense open sets, so it needs no assertion about every lift of a given
base point.

## A dense open in one twisted space

`TransitionDensity.dense_regular` applies to a connected reductive group
$G$ with geometrically inner twist $\alpha$. Write $L=\bar F$ and choose
$t\in G(L)$ such that $\alpha_L=\operatorname{Int}(t)$. For $p\in G(F)$
the twisted adjoint automorphism becomes $\operatorname{Int}(p_L t)$
after extension to $L$, by `baseChange_innerIso_hom` and `innerIso_mul_hom`.

1. `regular_of_centralizer` supposes that the centralizer of $s=p_L t$
on all test schemes is a maximal torus $T$ of $G_L$. Since $s$ commutes with
itself, it lies in $T(L)$. Take a Borel $B$ containing $T$ by
`BorelExistence.exists_isBorelSubgroup_containing`. Conjugation by $s$
restricts to inner automorphisms of both $B$ and $T$, giving the invariant
Borel pair for `TwistedSemisimple`. Over $F$, let $Z$ be the closed subgroup
representing the fixed points of the twisted adjoint automorphism. By
`FiniteOrderFixed.endomorphismFixedSubgroup_baseChange`, $Z_L$ represents
the fixed points of conjugation by $s$. On every test scheme this is the
centralizer of $s$, hence $Z_L\simeq T$. By `IsTorus.of_baseChange`, $Z$
is a torus. In particular it is smooth, affine, commutative and connected,
so its identity component is itself. This gives a `RegularModel` at $p$.
2. In `regular_open`, [stronglyRegularGroupOpen](../../GroupScheme/Absolute/StronglyRegularGroupOpen.md)
gives a nonempty Zariski open $U\subseteq G_L$ with the required centralizers.
Take its inverse image by right translation by $t$, then the image of that
open under $G_L\to G$. The latter map is open, so this produces a nonempty
open $D\subseteq G$. Over the image of an $F$-section $p$, the entire
fibre is the image of the extended section $p_L$ by `range_geometricRationalPoint`.
That image is a singleton. Thus if $p$ lies in $D$, the point $p_L t$ lies
in $U$ and the first step applies.
3. The smooth connected scheme $G$ is integral by
`CharacterLatticeProof.isIntegral_of_smooth`. By
[rationalLocalDensity](../../AlgebraicGeometry/PointTopology/RationalLocalDensityProof.md),
evaluation of an $F$-section at the unique point of $\operatorname{Spec} F$
is continuous from the local field topology to the Zariski topology, and
every nonempty analytic open set has Zariski dense image. Thus the preimage
of $D$ is open and meets every nonempty analytic open set. It lies in the
strongly regular locus, whose interior is therefore dense.

## The two projections

Use $H(F)$ as the common base and put $f=\pi_E$ and $g=e^{-1}\circ\pi_B$
on rational points. Both maps are continuous open surjections by
[AuxiliaryAction](AuxiliaryAction.md) and the homeomorphism obtained by
composing `ChartIso.points` with right translation by the offset. Write
$P,Q,R$ for the strongly regular loci in $J(F),V(F),H(F)$ respectively.
Their interiors are dense by the preceding argument.

For the first projection, `dense_partners` forms the open set

$$W=\operatorname{int}(R)\cap g(\operatorname{int}(Q)).$$

The image in this intersection is open by openness of $g$ and dense by
continuity and surjectivity of $g$. Thus $W$ is dense. Its preimage under
$f$ is open by continuity and dense by openness of $f$. Intersecting that
preimage with $P$ gives a relatively open set dense in $P$, since it contains
the ambient dense set $\operatorname{int}(P)\cap f^{-1}(W)$. Each point of
this relatively open set has a partner in $\operatorname{int}(Q)$ with common
base point in $R$. For the second projection, exchange $f,P$ with $g,Q$.
The equality $g(q)=f(p)$ again puts $\pi_E(p)$ in $R$, as required on the
first base by `ChartIso.paired`.
