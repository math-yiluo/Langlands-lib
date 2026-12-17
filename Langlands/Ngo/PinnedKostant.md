# Simultaneous realization of the Kostant section and Weyl cover

`PinnedKostantStatement` states the joint existence assertion of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §1.3.3, p. 11, including
(1.3.4). This file states the assertion and proves the compatibility of
the characteristic bound used to formulate it.

Let $D$ be a finite reduced based root datum with both lattices, and let
$k$ be a field of characteristic zero or characteristic greater than twice
`coxeterBound D.base`. The bound is the maximum of height plus one over
all roots, with zero for an empty system. `coxeterBound_map` reindexes
this maximum using the bijection of root indices and preservation of
heights. Thus `goodCharacteristic_split_iff` allows the hypothesis on
$D$ to be used directly for its pinned Chevalley realization over $k$.

The statement chooses a characteristic morphism and Kostant section for
that realization, in the sense of `IsCharacteristicMap` and
`IsKostantSection`, before choosing a base scheme $S$ over $k$ or an
étale right torsor of based automorphisms on $S$. For each such choice it
asserts existence of both the toral twist $A$ and the pinned form $B$.
For **every** pair of realizations, `PinnedKostant` requires the following
data on the same twisted quotient.

* The group $B$ is relatively quasi-split. There are Lie scheme models
  for the split group, its pullback and $B$. A `ToralTwist.KostantPair`
  gives the characteristic morphism and its section on the last model
  with the prescribed split descriptions in outer frames. The section
  identity follows from `ToralTwist.KostantPair.section_comp`.
* The toral cover is finite, flat and surjective, and étale over the
  open defined by invertibility of the discriminant. A twisted Weyl
  group with its action is supplied by `ToralTwist.Weyl`. Its action
  on lifts of tests in that open is simply transitive. The cover
  properties give étale local lifts by `ToralTwist.locally_lifts`.
* For every scheme $T$ over $S$, pullback of functions from the quotient
  after this base change is bijective onto the functions invariant under
  the twisted Weyl action. This is the map `ToralTwist.Weyl.quotientMap`.
