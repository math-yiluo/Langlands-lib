# Parabolics with a fixed Levi under scalar extension

Let $K/k$ be a field extension, $G$ and $G_K$ connected reductive, and
$i:M\hookrightarrow G$ a closed embedding with $M$ connected reductive.
Suppose $M$ and $M_K$ have the same rational character rank.
`ScalarParabolics.parabolicEquiv` identifies the rational parabolic subgroup
functors of $G$ with Levi embedding $i$ with those of $G_K$ with Levi
embedding $i_K$. It sends a subgroup functor to its base change. This
formulation identifies images independently of their chosen presentations.

The construction is derived from the split component and cocharacter
presentations of rational parabolics in `Langlands.GroupScheme`.

* `rank_height` uses freeness of the rational characters to compute their
  rank as the real dimension of the space of real additive heights.
  `rank_iso` uses pullback of characters in the two directions of an isomorphism.
* `splitComponent` shows that a split component $A$ of $M$ remains one
  after extension, assuming $M_K$ connected reductive. The central split
  torus $A_K$ embeds in a split component $T$ of $M_K$. The character
  restriction theorem computes the ranks of $A$ and $T$ as the corresponding
  rational character ranks. A monomorphism of split tori of the same rank
  is an isomorphism, by `splitTorus.isIso_of_mono_of_card_eq` in split coordinates.
* `presentation` uses `parabolicRootPresentationExistence` to realize each
  parabolic as the dynamic parabolic of a cocharacter of any chosen split
  component of its Levi, with centralizer represented by the Levi embedding.
  `ascent` extends this presentation using base change of dynamic parabolics
  and centralizers and `fixedLeviParabolicModel`. This direction needs no rank
  assumption.
* For `descent`, the given upper parabolic supplies reductivity of $M_K$.
  Use $A_K$ in its presentation. Every cocharacter of this split torus is the
  extension of a cocharacter of $A$. Faithfully flat descent of equality of
  representable subgroup functors identifies the downstairs centralizer with
  the image of $i$. The same model construction then gives a parabolic with
  the required Levi over $k$ whose base change is the given parabolic.
  Faithfully flat reflection of equality of ranges also gives injectivity.
