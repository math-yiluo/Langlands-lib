# Components of the automorphism quotients

`automorphismIndices` proves [the automorphism index formulas](Automorphisms.md).
Use that page's notation, with $H=\widehat H$ for the subgroup `D.dual`.
The main step is to prove that $C/(C\cap R)$ is finite, where
$C=Z\cap A$ and $R=HU^0$. We derive this from the
[global character coordinates](Global.md) by taking the norm of a continuous
family in the centre. Openness and connectedness then identify the relevant
components in the complex quotient topologies.

## Central lifts

For $x=(x_1,x_2)$ in the endoscopic extension write
$c_x(g)=x_1gx_1^{-1}g^{-1}$. Normalizing the extension implies
$c_x(g)\in H$, since the corresponding commutator in the extension has
trivial projection to $W$. Conversely, the conditions
$c_x(g),c_x(g^{-1})\in H$ for all $x$ give the two inclusions for
normalization. For $z\in Z$ the first of these conditions implies the
second by centrality. Conjugation by $s$ on $Z$ is the twist, since
$s$ times the inverse twisting matrix belongs to $\widehat G$.
Thus $zsz^{-1}s^{-1}\in Z$ automatically. This proves `central_iff`,
and the fixed centre $U$ lies in $C$ because all its commutators are
trivial.

## A finite set of representatives

Write $\chi_z$ for the character corresponding to $z\in Z$ on the
finitely generated abelian group $M$, $\rho$ for the Galois action on
$M$, $p$ for the projection from $W$, and $d$ for the pullback of
the twist. Put
\[
 r_x=\rho(p(x_2^{-1}))-1,\qquad
 S=\{r_x(dm)-r_x(m): x\in D.\mathrm{group},\ m\in M\}.
\]
The character of $c_x(z)$ at $m$ is $\chi_z(r_x m)$. It follows
that $\chi_z$ is trivial on $S$ exactly when every $c_x(z)$
commutes with $s$ (`equations`). In particular this holds for $z\in C$.

As in the [component calculation for characters](../../Endoscopy/LocalDuality/ComponentsProof.md),
one can take a logarithm after killing torsion. Let $P=M/\langle S\rangle$,
let $T$ be its finite torsion subgroup,
and set $t=|T|$. For any such $z$, $\chi_z^t$ descends to the free
abelian group $P/T$. By projectivity it lifts through
$\exp:\mathbb C\to\mathbb C^\times$. Pulling back gives an additive
map $\ell:M\to\mathbb C$ vanishing on $S$ with
$\exp\ell=\chi_z^t$ (`uniform_log`).

The action of $W$ on $M$ factors through a finite quotient $Q$,
since the kernel of $\rho$ is open in the compact Galois group.
Set $n=|Q|$. Define $y:\mathbb C\to Z$ by
\[
 \chi_{y(w)}(m)=\exp\left(\frac{w}{nt}\ell(m)\right).
\]
The evaluation coordinates induce the topology of $Z$, so $y$ is
continuous. We have $y(0)=1$, $y(1)^{nt}=z^t$, and all these
characters are trivial on $S$. Hence $w\mapsto c_x(y(w))$ stays in
the centralizer of $s$ in $\widehat G$ and starts at the identity.
Its image is connected, so $c_x(y(1))\in H$ by `D.dual_eq`.

Choose representatives $a_q\in W$ for $q\in Q$ and use `D.split`
to lift $a_q^{-1}$ to $x_q$ in the extension. Form the norm
\[
 N(w)=\prod_{q\in Q} \bigl((x_q)_1\,y(w)\,(x_q)_1^{-1}\bigr).
\]
The factors are central in $\widehat G$. Their evaluations at $m$
are $\chi_{y(w)}(\rho(p(a_q))m)$, so right multiplication on $Q$
permutes the factors when the argument is acted on by $W$.
Thus $N(w)\in U$. Continuity and $N(0)=1$ give $N(1)\in U^0$.
Moreover $N(1)y(1)^{-n}=\prod_q c_{x_q}(y(1))\in H$, hence
$y(1)^n\in R$ (`path_power`).

Consequently $z\,y(1)^{-n}\in Z[t]$ represents the same coset modulo
$R$ as $z$. The set $Z[t]$ is finite, since evaluation on finitely
many generators of $M$ embeds its characters into a finite product of
groups of $t$-th roots of unity. Choosing one such torsion element for
each coset of $C\cap R$ in $C$ gives an injection into this finite
set (`central_index`).

## Openness, components and indices

The [outer kernel formula](../../Endoscopy/Data/OutProof.md) gives
$A_0=HC=RC$, and $R$ is normal in $A$ because $H$ is normal
and $U^0$ is central. Thus $[A_0:R]=[C:C\cap R]$.
By [outer finiteness](OuterProof.md), $[A:A_0]=|O|$ is finite,
so $R$ has finite index in $A$.

The complex general linear group embeds as a closed subspace of pairs of
matrices by recording a matrix and its inverse. It is locally compact
and $\sigma$-compact. Polynomial equations make $\widehat G$ closed,
and $H$ is the identity component of a closed centralizer. The fixed
centre $U$ is closed by the commuting conditions. For $A$, impose
the two commutator conditions above and $gsg^{-1}s^{-1}\in Z$ on
$g\in\widehat G$. These are closed conditions on matrices, even with
no topological group assumption on $W$.

The multiplication map $H\times U^0\to A$ has $\sigma$-compact
domain and image $R$. Translate the images of a countable compact
cover by finitely many coset representatives. These closed sets cover
the locally compact Hausdorff group $A$, so by Baire one has nonempty
interior. Translating back proves $R$ open in $A$ (`open_product`).

Take $X=A$ or $C$, and let $q:X\to X/(X\cap H)$ be the quotient.
The subgroup $q(X\cap R)$ is open and hence closed. It equals
$q(U^0)$, since in any decomposition $x=hu\in X$ with $h\in H$
and $u\in U^0$, we have $h\in X$. It is therefore connected and
equals the identity component. Its preimage is $X\cap R$, so
surjectivity gives the component order $[X:X\cap R]$
(`quotient_component`). For $X=C$ the kernel of `centralMap` is
precisely $C\cap H$.

This gives the two component orders $[A:R]$ and $[A_0:R]$.
Multiplicativity along $R\le B=HU\le A_0\le A$ gives all the stated
factorizations, with `barredAutOrder` equal to $[A:B]$ and
`centralDefect` equal to $[A_0:B]$. All these indices are positive
because $[A:R]$ is finite.
