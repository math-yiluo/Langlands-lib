# Inner changes on stable orbital classes

Mœglin–Waldspurger discuss the dependence of the action on the pinning
and its disappearance on the stable quotient in *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.6 p. 40. For the action associated
with a Levi and an endoscopic datum see I.3.2 p. 59. The convention for
conjugation and the source character here follows I.2.1 p. 28 as explained
in [PairAction](PairAction.md). The source is
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

`TransitionAction.quotientAction` gives a sufficient criterion for
factoring a [group of chart changes](TransitionAction.md) through a
quotient on stable orbital classes. It uses a nonempty matching locus
and [descent laws](LocalCoordinates.md). The group of representatives
$R$ and the normal subgroup $N$ are parameters. Identifying a specific
quotient with a group of endoscopic automorphisms and checking the
criterion for it are separate problems.

## Hypotheses on a representative

Write $J$ for the auxiliary group, $H$ for its quotient by the auxiliary
central torus, and $\pi$ for the projection. Let $u$ be the twist on $J$,
with induced twist $v$ on $H$. Use $a\cdot_t x=a^{-1}x\,t(a)$ for twisted
conjugation. In geometric identities rational points are extended to
$\overline F$.

`Inner` asks for $b\in G(F)$ and $k\in J(\overline F)$ for each $g\in N$
with the following properties.

* The source chart acts by $b\cdot_\alpha x$ and the scalar of $g$ is
  $\omega(b)$.
* The target chart acts on $H(F)$ by $\pi(k)\cdot_v y$.
* The ordinary fiber product character of $g$ is trivial at each point
  $(a,a')$ of that group satisfying $k^{-1}ak=a'$.

The last condition concerns an ordinary conjugation. The corresponding
assertion for the normalized weight on the **twisted** graph is a
conclusion of `weight_one`.

## Proof

`stableAction` descends the action to the stable orbital quotient by
checking multiplication and the identity on test representatives.
`stableAction_range` identifies its image with the group used by
`Symmetries`.

For a regular auxiliary point $p$ whose projection is strong,
`exists_conjugate` shows that $k\cdot_u p$ is rational. For each Galois
automorphism $\tau$, the projection of $k\tau(k)^{-1}$ stabilizes
$\pi(p)$ because the image of this point in the target chart is rational.
The [stabilizer comparison](TransitionClass.md) at the semisimple lift
$p$ uses the commutative regular centralizer downstairs to lift this
stabilization. Thus $k\cdot_u p$ is Galois fixed. Its rational descent
$q$ projects to the chart image, so alignment gives strength there and
hence regularity upstairs.

Apply this construction at one matching pair $(r,x)$. The transformed
pair $(s,b\cdot_\alpha x)$ has factor $\omega(b)\Delta(r,x)$ by the
factor law at central element $1$. Comparing with the normalized
transition and cancelling units gives weight $1$ at $(r,s)$. For any
rational pair $(p,q)$ on the twisted graph,

$$
q s^{-1}=k^{-1}(p r^{-1})k.
$$

The character condition therefore gives value $1$ on the displacement
of the two pairs. The weight comparison proves `weight_one` everywhere
on the rational twisted graph, including points outside the matching
locus.

For each strong projected row, evaluate the transformed stable class at
$q$ above. The transition formula and the weight identity give the
original evaluation at $p$. Stable covariance identifies the two
evaluations of the transformed class since $p$ and $q$ are geometrically
conjugate. Strong rows determine stable classes, proving
`stableAction_inner`. The quotient universal property gives the action
of $R/N$, and surjectivity of the quotient map gives
`quotientAction_range`. No triviality on the space of tests is required.
