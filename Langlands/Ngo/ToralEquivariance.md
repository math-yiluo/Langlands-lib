# Equivariance of the split discriminant and covering

`Langlands.Ngo.ToralEquivarianceStatement` states the naturality underlying
the stability under outer automorphisms in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §1.10, Lemma 1.10.1, printed p. 20. It extends the symmetry
of the split construction of §1.1, pp. 8–9, to any isomorphism $e:P\to Q$ of
root data with finite root sets, over any commutative ring $k$.

The isomorphisms `toralSpaceIso k e` and `toralBaseIso k e` from $Q$ to $P$
commute with the quotient maps over $\operatorname{Spec} k$. The space map
intertwines left translation by $e w e^{-1}$ on the source with translation
by $w$ on the target. The induced map on invariants sends the all-root
product for $P$ exactly to that for $Q$. The regular opens downstairs and
their inverse images upstairs pull back to their counterparts for $Q$.

In particular each based automorphism, representing the split outer symmetry,
preserves the equation of the discriminant, hence also its principal ideal
and its complement. No choice of a positive system enters the product. The
proposition concerns split objects and does not assert descent to a twist.
