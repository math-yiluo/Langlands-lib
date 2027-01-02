# Opposition on full-rank Levi families

`LeviOppositionStatement` asks for an additive involution of
`Connected.LeviFamily` for each size $t$. Each coordinate retains the full
category of finite-length objects at support rank $t$ on its standard Levi.
`literalComponent` evaluates this family and pulls back along the inverse
of `leviRationalPointHomeomorph`, so the representation acts on the literal
subgroup of the ambient rational points. Addition of family morphisms is
pointwise, as in `leviFamilyPreadditive`.

For $J=K^*$ the associated subset, choose a lift $n_K$ of the longest
representative for $K$. The coordinate `view` identifies $(WY)_K$ naturally
with $Y_J$ pulled back by $x\mapsto n_K^{-1}xn_K$. Distinct paired indices
use inverse lifts. Using the two coordinate isomorphisms in succession,
`IsOppositionSquare` specifies the comparison $s_Y:W^2Y\to Y$ at $K$ by
the action of $n_K n_J$ on $Y_K$. This keeps the inner action of the square
of a lift even when $J=K$. The coherence equation is $W(s_Y)=s_{WY}$.

This is an internal geometric formulation of the involution in
`Langlands.CategoryTheory.RankOneBoundaryStatement`. The labels and the
product in the square come from `associatedSubset_involutive` and
`longestRep_associatedSubset` in `Langlands.Group.RelativeWeylAssociatedSubsetEquiv`.
Indeed two successive pullbacks conjugate by the inverse of the product,
which explains the action by the product in the comparison. The underlying
rank categories and their charts are those of `Connected.Parabolic`.
