# A strong norm has torus centralizer on the target

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.8 pp. 11–12 and I.1.10 pp. 13–14
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
strong regularity relative to the source is tested on the corresponding
geometric source class. This module derives target regularity for the
[geometric norm charts](GeometricNorm.md) in characteristic zero.
It uses their Weyl compatibility and allows a disconnected commutative
centralizer on the source.

For a rational target point $\delta$ with `N.Strong δ`,
`NormData.target_torus` proves that any group scheme representing the **full**
fixed subgroup of the target adjoint action is a torus. For a connected
reductive target, `NormData.target_regular` also supplies a `RegularModel`,
including twisted semisimplicity. The embedding `NormData.targetPoint` uses
this model to include the strong norm locus in the regular locus, preserving
the underlying rational point. There is no rational matching hypothesis.

## Geometric argument

Write the source representative as $te$, with $t$ in the pinned torus
$T$. The [principal cocharacter](NormCocharacter.md) is fixed by
$\operatorname{Ad}(te)$ and has centralizer $T$. Since the full fixed
subgroup is commutative, it centralizes this cocharacter on every test
scheme. Thus `NormChart.fixed_le_sourceT` puts the full fixed subgroup
inside $T$.

Let $y$ normalize the target torus $T'$ and commute with $\xi(t)$.
Weyl compatibility lifts its action to an element $x$ fixing the twisted
origin $e$. Write $x^{-1}tx=s$. Then $\xi(s)=\xi(t)$, so the kernel
calculation of [NormClass](NormClass.md) gives $u\in T$ conjugating $se$
to $te$ in the twisted space. Consequently $xu$ centralizes $te$, whence
$x\in T$. The action of $y$ fixes every $\xi(r)$ and these exhaust the
target torus points. The split torus centralizer criterion makes the
torus automorphism the identity. This proves `NormChart.targetWeyl_trivial`.

`WeylRegularCentralizer.pointCentralizer_le_range` now puts the entire
target centralizer of $\xi(t)$ in $T'$. The reverse inclusion follows
from commutativity. The target origin acts trivially by adjunction, so
transporting by the target conjugator gives `NormChart.strongCentralizer`
for an arbitrary strong point. On rational points, base change of the fixed
subgroup and descent of tori identify the full centralizer over the base
field. The maximal torus criterion in [TransitionDensity](TransitionDensity.md)
provides the regular model.
