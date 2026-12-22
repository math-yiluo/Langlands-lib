# Weyl transport of real Levi parameters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.1, p. 3 and I.3.1, pp. 54–55, definition before (8)
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
give the [fixed split center](SplitCenter.md) and the
[rational Weyl sets](LeviWeyl.md). Here we derive the action of the
latter on the former and on the associated real parameter spaces.

For a [Levi space](Parabolic.md) $A=\widetilde M$, `A.Center` uses the
automorphism of $M$ induced by its rational origin. For a choice $C$ of
this center, `A.inclusion C` denotes the composite $i_C:C\to M\to G$.
For another Levi space $B$ with center $D$ and a coset $s\in W(A,B)$,
`ParameterMap C D s` consists of an isomorphism $e:C\to D$ satisfying
$$
i_D e=\operatorname{Int}(g)i_C\qquad(g\in s)
$$
and the real linear equivalence induced by postcomposition on
cocharacters. This uses left conjugation. The formula compares maps
of group schemes over the ground field.

`WeylParametersStatement` gives a center for every $A$ and a unique
transport for each such $C,D,s$. The identity coset acts as the identity
when using the same center on both sides. Given $s\in W(A,B)$ and
$t\in W(B,H)$, the transport along $ts$ is the composite along $s$
and then $t$, on both tori and real spaces. In particular the inverse
coset acts by the inverse maps. The statements allow different rational
origins even for two presentations of the same embedded space.
