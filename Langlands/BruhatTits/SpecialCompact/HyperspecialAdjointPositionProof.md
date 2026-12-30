# Adjoint conjugacy in good position

`hyperspecialAdjointPosition` proves `HyperspecialAdjointPositionStatement`.
The argument adapts the correction by a Weyl representative in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.2.2, proof of (5), pp. 624–625
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
There the transporter lies in $G(F_v)$ and the tori lie in a minimal Levi.
Here $F$ is any nonarchimedean local field, $i:A\to G$ is a split subtorus
and $p:G\to G_{\mathrm{ad}}$ is an adjoint quotient. Write $\alpha$ for
the action of the given $x\in G_{\mathrm{ad}}(F)$ on $G$ and $I_f$ for
conjugation by $f\in G(F)$. We will find $k\in K'$ such that $p(k)x$
fixes $A$ pointwise over every test scheme and still carries $K$ onto $K'$.

## Two tori at one vertex

Write $K,K'$ for the groups of integral points of the two models and
$s,t$ for the generic embeddings of their specified maximal split tori.
Transport the generic identification of the first model by $\alpha$.
Its integral points now equal $K'$ and its torus embedding is $\alpha s$.
The special fibre stays connected reductive. For the two supplied split
integral tori, the argument uses closedness and generic maximality.
Their special-fibre maximality hypotheses are redundant here.

`Position.common` applies `Cartan.exists_special_modelHom_of_descent` in
one building datum to both models. Each receives a morphism, inducing the identity generically,
from a full building model at a translate of a special point. The two
translated points coincide since the compact stabilizer at the first
has a unique fixed point in the reduced building and fixes the second.
Thus both morphisms can be taken from the same model at $g v$, with $v$
special in the base apartment.

Write $d$ for the base apartment's maximal split torus embedding.
`Position.align` sends its integral torus at $g v$ through the model
morphism. The resulting torus map has generic fibre $I_g d$ up to
isomorphism, hence is a closed embedding by the split generic fibre
criterion. The Henselian conjugacy result for integral split tori gives
elements $k_1,k_2\in K'$ and torus isomorphisms $b_1,b_2$ such that,
for $f_j=k_jg$,
$$
I_{f_1}d=\alpha s b_1,\qquad I_{f_2}d=t b_2.
$$

## Returning to rational normalizer points

Both $s$ and $t$ contain the given split subtorus $i:A\to G$.
`Position.conjugate` factors them through the connected reductive
centralizer of $A$. Maximality passes to this closed subgroup. Rational
conjugacy there gives $l\in Z_G(A)(F)$ and an isomorphism $e$ such
that $I_l t=s e$. Consequently
$$
y=p(f_1^{-1})\,x\,p(l f_2)
$$
acts on $d$ through $b_1^{-1} e b_2$.

`Position.rational` realizes this action by a rational normalizer point
of $G$. Pull back the adjoint quotient along the constant $y$ on the
source torus of $d$. This gives a flat surjective cover and a lift of
$y$ on it. On every test scheme over the cover, conjugation by the
lift acts through the specified torus automorphism. Its inverse acts
through the inverse automorphism, so the lift belongs to the normalizer.
The same automorphism $b_1^{-1} e b_2$ works on every test scheme, so
`RelativeWeylSurjective.exists_inv_mul_mem_torusCentralizer` applies even
if the cover is disconnected. It gives a rational normalizer point $n$
such that $n^{-1}$ times the lift centralizes $d$ over the cover.
Evaluating at the pullback of the universal torus point shows that
$I_n d$ and $\operatorname{Ad}(y)d$ agree after precomposition with the
covering morphism. A flat surjection is an epimorphism here, so these
maps agree over $F$. This avoids any assumption that $x$ lifts to $G(F)$.

## The correction

`Position.compact` takes a representative $m$ of this rational Weyl
class in the parahoric at $v$, using
`WeylRepresentatives.special_parahoric_normalizer_surjective`.
It lies in the compact stabilizer there. Equality of classes gives
$I_m d=I_{f_1}^{-1}\alpha I_l I_{f_2}d$.

`Position.correct` takes
$$
k=f_2m^{-1}f_1^{-1}=k_2(gm^{-1}g^{-1})k_1^{-1}\in K'.
$$
The middle factor stabilizes $g v$ and belongs to its compact stabilizer
by conjugation. The action identity gives
$I_k\alpha I_l I_{f_2}d=I_{f_2}d$. The embedding $i$ factors through
$I_{f_2}d=t b_2$ and $I_l i=i$, hence $I_k\alpha i=i$.
Finally `Position.finish` evaluates this equality on every test scheme.
The element $p(k)x$ still carries $K$ onto $K'$ since $k$ normalizes
$K'$.
