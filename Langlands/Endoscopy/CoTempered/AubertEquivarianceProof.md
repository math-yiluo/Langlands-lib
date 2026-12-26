# Proof of full-group equivariance

`Langlands.Endoscopy.CoTempered.aubertEquivariance` proves
`AubertEquivarianceStatement`.

Write $j:H\to G$ for the restriction map of the `AubertModel` $M$, $D$ for
its duality functor on the full subcategory $Q$, and
$\iota:D(\sigma|_H)\simeq\rho|_H$ for its comparison isomorphism. For a
full-group endomorphism $f$ of $\sigma$ let $f|_H$ be its restriction,
an endomorphism of $\sigma|_H$ in $Q$, and let

$$
k_f=\iota\circ D(f|_H)\circ\iota^{-1}
$$

be its transported dual (`dualMap M.D M.ι M.ι`, the private abbreviation
`transportedMap`). Let $\ell$ be the underlying linear map of $k_f$ on
the carrier $V$ of $\rho$.

## Reduction to commutation with $\rho$

The first clause of `FullEndomorphisms`, stability of $Q$ under
retracts, is a hypothesis of the statement. For the second clause it
suffices to show that $\ell$ commutes with $\rho(x)$ for every $x\in G$.
Then $\ell$ is an intertwiner $k$ of $\rho$, and $k|_H=k_f$ by
`smoothHom_ext`, because the underlying linear maps agree by definition.

Since $k_f$ is a morphism of $\rho|_H$, the map $\ell$ commutes with
$\rho(j(y))$ for every $y\in H$, that is, with $\rho(x)$ for every $x$
in the image of $j$. When $j$ is surjective this is every $x$.

## The outside representative

In the other case the image of $j$ has index two, and `EquivariantAt`
holds at some $a$ outside the image. It supplies a continuous automorphism
$\theta$ of $H$ with $aj(y)=j(\theta y)a$, stability of $Q$ under
pullback by $\theta$, the functor $E$ (`twist`) of pullback by $\theta$,
and a natural isomorphism $\alpha:D\circ E\simeq E\circ D$, written in
Lean as `E ⋙ D ≅ D ⋙ E`, satisfying the compatibility square of
`EquivariantAt`. The maps $t=\sigma(a)$ and $c=\rho(a)$, given by
`componentMap`, are morphisms $\sigma|_H\to E(\sigma|_H)$ and
$\rho|_H\to E(\rho|_H)$.

The private categorical lemma `dualEquivariance` is stated for functors
$D,E$ on any category, a natural isomorphism $\alpha$ as above, an
isomorphism $i:D(X)\simeq Y$ and maps $t:X\to E(X)$, $c:Y\to E(Y)$ with

$$
E(i)\circ\alpha_X\circ D(t)=c\circ i .
$$

It shows that an endomorphism $f$ of $X$ with $t\circ f=E(f)\circ t$
gives $k=i\circ D(f)\circ i^{-1}$ with $c\circ k=E(k)\circ c$. As $i$
is an isomorphism it suffices to compare both sides after composing with
$i$. Using $k\circ i=i\circ D(f)$, the square, functoriality of $D$, the
hypothesis on $f$ and naturality of $\alpha$ at $f$,

$$
c\circ k\circ i=c\circ i\circ D(f)
=E(i)\circ\alpha_X\circ D(E(f))\circ D(t)
=E(i)\circ E(D(f))\circ\alpha_X\circ D(t),
$$

and $E(i)\circ E(D(f))=E(k)\circ E(i)$, so the right side is
$E(k)\circ c\circ i$.

The private lemma `componentCommutes` applies this with $X=\sigma|_H$,
$Y=\rho|_H$, $i=\iota$ and $f|_H$ in place of $f$. Pullback by $\theta$
leaves underlying linear maps unchanged, so the hypothesis
$t\circ f|_H=E(f|_H)\circ t$ says $\sigma(a)f=f\sigma(a)$, which holds
because $f$ is $G$-equivariant. For the same reason the conclusion says
$\rho(a)\ell=\ell\rho(a)$.

## Every element of $G$

Let $x$ lie outside the image of $j$. A subgroup of index two contains
the product of two elements outside it
(`Subgroup.mul_mem_iff_of_index_two`), so $xa^{-1}$ lies in the image.
Hence

$$
\ell\rho(x)=\ell\rho(xa^{-1})\rho(a)=\rho(xa^{-1})\ell\rho(a)
=\rho(xa^{-1})\rho(a)\ell=\rho(x)\ell .
$$

Together with the elements of the image this gives commutation with all
of $\rho$.

## Scope

The statement and its motivation, the passage to full-group summands in
the proof of Lemma 6.3.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §6.3, are described on the page
of `AubertEquivariance`. The proof uses the natural isomorphism and its
compatibility square only as the hypothesis `EquivariantAt`, and
constructs neither.
