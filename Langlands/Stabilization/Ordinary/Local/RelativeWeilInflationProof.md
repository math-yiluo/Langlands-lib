# Proof of the relative inflation criterion

`relativeWeilInflation` proves `RelativeWeilInflationStatement`, a relative
Weil group version of the restriction argument in Arthur, *A stable trace
formula III*, §8, pp. 120–121 and 127.

## Characters on the kernel

Write $j:C_E\to W_{E/F}$ for the canonical inclusion `inclusion` in the class
extension and $\pi:W_{E/F}\to\mathrm{Gal}(E/F)$ for its projection. By
exactness (`RelativeWeilGroup.exact`) the image of $j$ is the kernel of $\pi$.
The action of $W_{E/F}$ on $A$ factors through $\pi$ by hypothesis, so $j(C_E)$
acts trivially. The cocycle identity therefore makes $f=z\circ j$ a
homomorphism. It is continuous since $z$ and $j$ are continuous.

Fix $w\mid v$. The private lemma `contains_units` shows that the image of
$\iota_{v,w}$ contains the image of $E_w^\times$ under the composite
$E_w^\times\to C_E\to W_{E/F}$. The map `reciprocityUnits` from the local Weil
group $W_{E_w}$ to $E_w^\times$ is surjective: it is the projection to the
topological abelianization followed by the reciprocity candidate, an
isomorphism. Given $x\in E_w^\times$, choose $y\in W_{E_w}$ with image $x$.
The third condition of `IsLocalRelativeWeilMap` gives
$\iota_{v,w}(c(y))=j(x)^{-1}$, where $c:W_{E_w}\to W_{F_v}$ is
`completionWeilMap`. Hence $j(x)=\iota_{v,w}(c(y)^{-1})$.

If $z$ is locally a coboundary at $v$, its value at these elements is one,
because they act trivially on $A$. Under the degree-one hypothesis, $f$ is
therefore trivial on the image of $E_w^\times$ for all but finitely many
places $w$ of $E$ of prime absolute norm. The private lemma `detect` composes
$f$ with each coordinate of the topological isomorphism $A\simeq(\mathbb
C^\times)^I$. Each coordinate is a Hecke character of $E$ whose finite
components are trivial at these places, so `degreeOneHecke` shows that it is
trivial. The isomorphism is injective, so $z$ is one on all of
$\ker\pi=j(C_E)$. The first part of `frobeniusDetection`, applied with the
whole kernel as the testing set, gives the unique descent to
$\mathrm{Gal}(E/F)$ and the equivalence of neutrality.

## Testing at completely split places

The public lemma `RelativeWeilInflation.split_test` concerns all but finitely
many places $w$ of $E$ of prime absolute norm. It excludes the finitely many
places of $E$ above the given set $V$ and the finitely many ramified places.
For the remaining $w$, the relative inertia degree is one, because the absolute
norm of $w$ is a power of the absolute norm of $v=w\cap F$ with exponent this
degree. The ramification index is also one. Ramification indices and inertia
degrees of the places above $v$ are all equal, since $E/F$ is Galois
(`Ideal.ramificationIdx_eq_of_isGaloisGroup`,
`Ideal.inertiaDeg_eq_of_isGaloisGroup`). By `localDegree_eq` every local
degree above $v$ is then one, so $v$ splits completely. Thus local neutrality
at all completely split places outside $V$ implies the degree-one hypothesis
and hence descent.

Conversely, `range_projection_comp_eq` identifies the image of
$\pi\circ\iota_{v,w}$ with the decomposition group of $w$. By
`card_range_decompositionHom` its order is the degree of $E_w/F_v$, which is
one at a completely split place. This is the private lemma `image_at_split`.
The local image thus lies in $\ker\pi$. By the first part of
`frobeniusDetection`, descent gives a coboundary witness at each element of
$\ker\pi$. Such an element acts trivially on $A$, so the value of $z$ there is
one. This proves local neutrality with witness $1$.

## Role of the conventions

*Geometric reciprocity.* The local maps follow the geometric convention: on
the image of $W_{E_w}$, $\iota_{v,w}$ is the inverse of the idèle class of the
reciprocity unit. This inverse enters only in `contains_units`, where the
element of $W_{F_v}$ realizing $j(x)$ is $c(y)^{-1}$ instead of $c(y)$. Only
the subgroup $\iota_{v,w}(c(W_{E_w}))$ is used afterwards. It equals the image
of $E_w^\times$, so the convention changes the witnesses and not the
conclusions. The identification of the Galois image with the decomposition
group uses the second condition of `IsLocalRelativeWeilMap`, compatibility
with the Galois action through the embeddings of $E$ into an algebraic
closure of $F_v$, and the description of the kernel by the image of
$W_{E_w}$.

*Finite Galois actions.* The action of the relative Weil group on $A$ is
assumed to factor through $\pi$. Hence $C_E$ acts trivially, $z\circ j$ is a
character, and `frobeniusDetection` applies to the surjection $\pi$. The
topological isomorphism with $(\mathbb C^\times)^I$ is used only to split $f$
into Hecke characters and need not respect the Galois action. The local maps
are continuous for the Krull topology of $\mathrm{Gal}(E/F)$, and the class
extension uses `relativeGaloisTopology`. Both topologies are discrete
(`DiscreteTopology.eq_bot`), so the continuity of $j$ and the topological
group structure of $W_{E/F}$ transfer between them.
