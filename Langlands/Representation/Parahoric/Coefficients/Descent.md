# Smooth modules at a finite level

In `Langlands.Parahoric.Coefficients`, let $k$ be a field and $q:A\to B$
a surjective homomorphism. Suppose $M$ is a smooth $k$-representation of
$A$ on which $\ker q$ acts trivially. `descendRep` factors the group
homomorphism to the units of the endomorphism ring through $q$ using a
set-theoretic section. `descendRep_apply` proves that $q(a)$ acts by the
original action of $a$, independently of the section. For discrete $B$,
`descend` bundles the resulting smooth action. It has the same vector
space and preserves finite dimensionality (`descend_finite`). The
coefficient, group and module universes are independent.

For any intertwiner between such modules, `descendMap` retains its linear
map. Equivariance follows by lifting an arbitrary element of $B$. The
lemmas `descendMap_apply`, `descendMap_id` and `descendMap_comp` give
its action and functoriality. If $q$ is continuous, `descendIso` identifies
the inflated action with $M$ by the identity in both directions
(`descendIso_apply`, `descendIso_inv_apply`).

For `I : Iwahori G`, `exists_level_trivialG` and `exists_level_trivialL`
show that every finite-dimensional smooth module of $G$ or $L$ is trivial
on some $K_i$ or $L\cap K_i$, respectively. By `exists_open_trivial` the
intersection of the open subgroups fixing the members of a finite basis
acts trivially. For $L$ the induced topology expresses this neighbourhood
as a trace from $G$, so in both cases the basis property supplies $i$.
For a compact topological group $G$ the quotient by $K_i$ and the image
of $L$ are finite discrete groups. Hence `descend` applies to the two
surjections of `I.levelHom i`.

This extends the descent constructions of
`Langlands.Representation.Parahoric.Iwahori` to arbitrary fields. The
basis is that of Dat, *Finitude pour les représentations lisses de groupes
p-adiques*, `dat-math-0607405-v1`, Définition 2.1, p. 4. See also the
inflation square in the proof of Corollaire 2.6, p. 7, and Crisp–Meir–Onn,
*A variant of Harish-Chandra functors*, `crisp-meir-onn-1607-04486-v1`,
Theorem 2.15(5)–(6), p. 10 and the finite-dimensional argument on p. 12.
The descent step uses neither Dat's additional pro-$p$ condition nor
complex coefficients or any division by group orders.
