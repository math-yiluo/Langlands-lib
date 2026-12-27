# Rational parabolics for descent

`DescentGeometryStatement` states the geometric choices used for descent
under induction. The source is Waldspurger, *La formule des traces locale
tordue*, arXiv:1205.1100v2, §§2.1–2.3, 5.3 (10), 5.4 (iv) and 6.4 (8).
We write $N\subset M\subset G$ for the underlying groups of the three
twisted spaces, in order from smallest to largest. These play the roles
of $M\subset L\subset G$ in §5.4 (iv). The ambient source is `X`.

## Two existence assertions

Fix `L : SourceLevi X M`, full lattice coordinates $e$ on the height image
of $\tilde M$, and a unitary character on $\tilde G$.
The field is nonarchimedean of characteristic zero.

* For every `Q : SourceLevi M N` with full
  lattice coordinates $d$ on the height image of $\tilde N$, one can
  choose a Euclidean space, a root set $R$, a Levi flat $b$, and a
  rational chamber system $C$ for `L` admitting `DescentGeometry C Q d`.
* If the character of $\tilde M$ is admissible, there are such ambient data and a `TraceOrbits` collection for $e$
  admitting this geometry for every member of the collection. The choices
  for $\tilde N$ can depend on the member. In particular $C$ is common
  to all the inducing families in this assertion.

The first assertion reflects the choice of a minimal Levi inside the
smaller Levi and a compatible special maximal compact subgroup. The
second uses standard inducing representatives relative to one minimal
Levi inside $M$, as in the restriction to the inducing families of
§§6.1–6.2 and the test in §6.4 (8). Thus a common choice works for the
representatives used there. The subgroup used for a compact picture of
`Q` itself is unrestricted by these two assertions.

## What is made compatible

`SameComposite` records composition of both the embeddings of group
schemes and the maps of twisted points. `RadicalProduct` requires equality
of the outer unipotent radical times the image of the inner one with the
radical of the composite. These are the two compatibilities for the
parabolic above an inner parabolic under the Levi quotient map.

In `DescentGeometry`, $b\subset a$ realize the height spaces of $\tilde M$
and $\tilde N$ respectively. Projection of heights from the latter to the
former is orthogonal projection on the common Euclidean space, in the
chosen lattice coordinates. The chamber systems $C$ and $A$ (for the
composite) have the same compact subgroup. The base radicals compose.
Over every chamber for $b$ there is a chamber for $a$ obtained by adjoining
the inducing radical, with the corresponding inclusion of positive sets.

For each Levi flat $Z$ in `leviSpaces R a`, `DescentFace` chooses a face
$S$ of space $Z$ and an actual intermediate twisted Levi $\tilde Y$. It
comes with the restricted character and measures through `SourceLevi`,
a unitary character, the specified composite embedding and a chamber
system for $\tilde N$ inside $\tilde Y$ using the roots `leviRoots R S`.
Its realization on $a$ is the same as for $A$. The outer compact subgroup
is common and the inner one is its inverse image. Each chamber $T$ inside
$\tilde Y$ gives the chamber $S\cup T$ for $A$ with the required radical
product. These conditions implement the passage to the relative family
on a face in the splitting and descent formulas of §5.3.

One generic $\xi\in a\cap b^\perp$ selects the face by `descentSection`
whenever the determinant `dDescent b (centralSpace R) a Z` is nonzero.
This is the section in §5.3 (10). In the zero terms any face of the
specified space can be used. The metric used for the determinant is the
same one used in the chamber systems.
