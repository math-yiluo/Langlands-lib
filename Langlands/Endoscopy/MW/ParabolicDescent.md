# From a geometric parabolic point to a rational pair

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.3.1, p. 51 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
assert that for a pair defined over $F$, nonemptiness of $\widetilde P$
implies rational nonemptiness of both spaces. For an inner twist they
describe $\widetilde M$ by the condition that its action belongs to
$M/Z(G)$.

Use the [normalizers in a rational chart](Parabolic.md) for an arbitrary field
$F$. The first assertion of `ParabolicDescentStatement` identifies existence
of a point of $\widetilde P$ over $\bar F$ with existence of a rational
origin of the pair. Such an origin includes the two induced automorphisms
and a point of both normalizers.

`GeometricallyInner` asks for $z\in G(\bar F)$ such that
$\operatorname{Int}(z)\theta$ acts identically on every $\bar F$-test.
This is the inner condition on the chart automorphism, with $\theta$
given geometrically by conjugation by $z^{-1}$. For this case the statement
gives existence for every pair and characterizes membership of $p$ in
$\widetilde M(T)$ by `ActsThrough θ (range A.m) p`. This predicate says
that over $T_{\bar F}$ the action of $p$ is conjugation by a point of $M$,
as an equality on all further tests. In Lean the test $U$ maps both to $T$
and to $\operatorname{Spec}\bar F$. Taking their fiber product as $U$
gives the stated description, and pulling back gives every other test.

This implements the adjoint image condition by a lift after extension of
scalars. Indeed, $pz^{-1}$ then implements the action in $G$ and is a
canonical choice of lift once $z$ is fixed. Membership in the joint
normalizer forces this element into $M$ by ordinary self-normalization
of the pair. The final conclusion gives equality of the Levi spaces as
families of subsets on all tests whenever the ordinary Levi images agree.
