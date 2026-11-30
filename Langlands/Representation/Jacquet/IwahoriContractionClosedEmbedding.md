# Descent of adapted Iwahori subgroups through closed embeddings

`IwahoriContractionClosedEmbeddingStatement` concerns topological groups `G`
and `H`, a group homomorphism `f : G →* H` that is a closed embedding, subgroups
`N`, `M` and `Nbar` of `H`, and an element `g` of `G`. The subgroups of `G`
in question are the pullbacks of `N`, `M` and `Nbar` under `f`. The statement
has three hypotheses:

- ordered factorizations `x = l * m * u` with `l ∈ Nbar`, `m ∈ M` and `u ∈ N`
  are unique in `H` (injectivity of `orderedIntersectionProduct ⊤ M N Nbar`);
- some open subgroup `J` of `G` has an ordered decomposition through the three
  pullbacks, i.e. every element of `J` is uniquely `l * m * u` with each factor
  in `J` and in the corresponding pullback
  (`HasIwahoriIntersectionDecomposition`);
- every neighborhood of `1` in `H` contains a compact open subgroup `K` with
  `IsIwahoriContraction K N M Nbar (f g)`.

The conclusion is that every neighborhood of `1` in `G` contains a compact open
subgroup `L` with `IsIwahoriContraction L (N.comap f) (M.comap f)
(Nbar.comap f) g`. The theorem `iwahoriContractionClosedEmbedding` proves the
statement for all universe levels.

## Proof

Because `f` is an embedding, a neighborhood `U` of `1` in `G` contains the
pullback of some neighborhood of `1` in `H`. Choose such a neighborhood for
`U ∩ J`, an adapted compact open subgroup `K` of `H` inside it, and let `L` be
the pullback of `K`. Then `L` is open, it lies in `U ∩ J`, and it is compact
because a closed embedding is a proper map.

An element `x` of `L` lies in `J`, hence factors as `l * m * u` through the
three pullbacks. Its image `f x` lies in `K`, hence also factors as
`l' * m' * u'` with factors in `K` and in `Nbar`, `M` and `N`. Uniqueness of
ordered factorizations in `H` gives `f l = l'`, `f m = m'` and `f u = u'`, so
`l`, `m` and `u` lie in `L`. The three conjugation containments, upper
exhaustion and the membership of `g` in the pulled-back Levi subgroup follow
by applying `f` to products, inverses and powers. For uniform contraction into
an open subgroup `A` of `G`, choose a neighborhood of `1` in `H` whose pullback
lies in `A`, an adapted subgroup `B` of `H` inside it, and a power of `f g`
contracting the opposite factor of `K` into `B`; the same power of `g` then
contracts the opposite factor of `L` into `A`.

## Source

Casselman, *Characters and Jacquet Modules*, Math. Ann. 230 (1977), Lemma 2.1,
printed p. 102, asserts that arbitrarily small compact open subgroups satisfy
these conditions for a parabolic subgroup and an element of its Levi factor
that contracts the unipotent radical. The statement here is a derived descent
lemma, not a result stated by Casselman: it moves such a basis from an ambient
group, for example a general linear group over a finite extension where the
relevant Levi blocks become diagonalizable, to the rational points of a closed
subgroup.
