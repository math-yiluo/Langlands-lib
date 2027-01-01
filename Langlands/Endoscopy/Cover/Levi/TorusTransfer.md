# Descent of a conjugacy class of maximal torus embeddings

`LeviTorusTransferStatement` isolates the transfer principle used in
Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), p. 1278, proof of Lemma 6.1.4. It is a
statement without proof.

Let $G$ be quasi-split over $F$, let $T$ be an $F$-torus and let $K$
be a separable closure of $F$. The homomorphism $e:T_K\to G_K$ is a
maximal torus embedding. `Descent.pullHom` pulls back along an
automorphism of $K/F$ and identifies the resulting source and target
with $T_K$ and $G_K$. Suppose that for every such automorphism the
resulting embedding is conjugate to $e$ by an element of $G(K)$.
Then there is a maximal torus embedding $j:T\to G$ over $F$ with
$j_K$ conjugate to $e$. `HomConjugate` compares morphisms on the given
domain. This retains the parametrization even if the image subgroup
already descends.

The perfect-field version is Kottwitz, *Rational conjugacy classes in
reductive groups*, Duke Math. J. 49 (1982), pp. 787–788, Lemma 2.1 and
Corollary 2.2. For the field convention see §0, p. 786. The statement
here also includes imperfect fields, in particular local fields of
positive characteristic. The extension uses Borel and Springer,
*Rationality properties of linear algebraic groups II*, Tohoku Math. J.
20 (1968), §8.6, pp. 483–484, on regular semisimple conjugacy classes
over arbitrary fields.

In more detail, use a rational maximal torus of $G$ to express the
conjugates of $e$ by a Weyl cocycle. This is the twisting of $G/T$ in
Kottwitz's argument, where the denominator denotes the chosen maximal
torus of $G$. The space of conjugators modulo that torus
depends only on the adjoint group. Thus the twisted homogeneous space
can be computed on the simply connected cover of the derived group,
with the corresponding torus and Weyl action. Over an infinite field,
density in the twisted torus gives a regular element. Its geometric
class is defined over $F$. The cited §8.6 gives a rational representative
in the quasi-split simply connected semisimple group. Its centralizer is
the torus, so a conjugator gives a rational point of the twisted
homogeneous space. For finite fields use the homogeneous-space argument
in Lemma 2.1. Passing from a geometric conjugacy to a conjugator over
$K$ is valid here because the transporter of parametrized maximal torus
embeddings is a torsor under the smooth centralizing torus. These are the
ingredients for the derived separable-closure formulation.
