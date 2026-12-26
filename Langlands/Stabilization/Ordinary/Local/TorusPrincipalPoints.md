# Rational points in the coordinates at full places

Arthur, *A stable trace formula III*, §8, Lemma 8.1 and proof
(pp. 118–124), tests a relation among local functions on images of
rational points of a torus. `TorusPrincipalPointsStatement` gives the
algebraic change of variables for this step. It is derived from Galois
descent of points and evaluation of cocharacters in field extensions.

Let $E/F$ be a finite Galois extension of number fields splitting the
affine torus $T$. Write $D=X_*(T_E)$ and $G=\operatorname{Gal}(E/F)$.
There is an additive equivalence
$r:(E^\times\otimes D)^G\simeq T(F)$ whose extension to $T(E)$ is
cocharacter evaluation. For every `FullPlace` $P$, let $v$ be its place
of $F$, $w$ the unique place of $E$ above $v$, and $M$ its common module
for $E_w^\times$. There is an equivalence
$e:(M\otimes D)^G\simeq T(F_v)$ specified after extension to $T(E_w)$
by `localEvaluation`. As in `TorusPointDescent`, the tensor products use
the integers and the groups are written additively.

For every invariant rational tensor $a$, the equality is
$$
\operatorname{readAt}_{P,e}(\operatorname{principal}(a))
= T(F\hookrightarrow F_v)(r(a)).
$$
The reason is that projection of a principal idèle to $w$ sends each
unit of $E$ to its image in $E_w$. Both sides therefore agree after the
injective extension from $F_v$ to $E_w$. This compares the group maps
before imposing any bounds or regularity conditions.
