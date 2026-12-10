# Ranks in lisse reduction systems

The kernel clause for successive reduction maps implies that both stalks
have the same reduction modulo the maximal ideal. In the finite free models,
this reduction is the tuple space over the residue field, whose dimension
recovers the rank. This residue-field argument supplies the equal ranks
needed for a compatible trivialization in the setting of Bhatt and
Scholze's reduction equivalence, Proposition 6.8.4(1).
[The pro-étale topology for schemes](https://arxiv.org/pdf/1309.1198v2#page=59)

`etaleRestrictionStalkIso` identifies the stalk of an étale restriction with
the stalk at the image point. The proof uses the étale inverse image
comparison after lifting the coefficient universe, then transports the
isomorphism back along the fully faithful coefficient lift.

Each geometric point lifts to a trivializing chart at each level, giving a
finite free model of its stalk. The rank comparison then applies inductively
from level zero. On a given level-zero chart, pull back any higher-level
trivializing chart to their fiber product. The common image of a geometric
point of the fiber product identifies the two chart ranks. The pulled-back
trivialization therefore has the level-zero rank, as asserted by
`lisseRestriction_uniformRank`.

The geometric points also jointly reflect epimorphisms. The surjectivity
clause in the reduction system thus implies `lisseTransition_epi`.
