# Compatible trivializations of lisse reduction systems

`liftedQuotientTower` consists of constant sheaves of finite free modules
at successive powers of the maximal ideal, with the quotient transitions.
Its coefficient ring and modules are lifted to the universe of the
pro-étale sheaf categories.

On an étale chart trivializing level zero, every level has the same local
rank, and all successor transitions are epimorphisms. The universe lift
preserves these epimorphisms and commutes with étale restriction and with
formation of the constant free quotient models.
The theorem `ProEtale.nonempty_iso_powQuotientTower_upperStar_comparisonUpperStar`
then trivializes the tower simultaneously on each w-contractible affine over
the chart. This is a local step towards the reduction equivalence stated
by Bhatt and Scholze in Proposition 6.8.4(1).
The comparison between the étale and pro-étale sites identifies successive
pullbacks with pullback along the composite scheme morphism.
[The pro-étale topology for schemes](https://arxiv.org/pdf/1309.1198v2#page=59)

`exists_lisseChart_towerCover` composes the level-zero étale cover with
w-contractible affine covers of its members. The resulting pro-étale
cover trivializes the system as a tower of module-valued sheaves.
