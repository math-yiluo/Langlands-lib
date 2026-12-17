# Open representation of the cameral root conditions

`CameralRootOpenStatement` states the representability assertion in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 2.4.6
(p. 36), for split data in good characteristic. For a realization
`M : Cameral.FixedModel k P` of the fixed Weil group $J^1$ over the
toral quotient, `Cameral.RootModel M` consists of an affine commutative
group scheme $J'$ with an open immersion into $J^1$ and an isomorphism
of its affine point functor with `Cameral.rootFunctor`. The embedding
must agree with the inclusion of the subgroup on every test algebra.
`Cameral.fixedModel` supplies an ambient model under the hypotheses of
the statement.

The file proves the remaining inclusion of Lemma 2.4.6 for any such
open representation. `RootModel.smooth` uses smoothness of the ambient
group and the open immersion. `RootModel.neutral` applies the smooth
relative identity component theorem to $J'$ and then
`RelativeIdentityComponent.comp_open` to the inclusion. This gives
one group scheme representing both fibrewise identity components with
compatible embeddings. `RootModel.contains_neutral` uses uniqueness of
the representing group to factor any given relative identity component
of $J^1$ through $J'$. The existence of the open representation itself
is stated here and is not used as an axiom.
