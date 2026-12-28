# The distribution of a word and the empty Levi presentation

`Transfers.Operators.wordDistribution` packages the scalar `value` of `LocalIntertwining` as an algebraic distribution on the ambient group. Each residual occurrence contributes the twisted distribution of its induced model with the prescribed self-intertwiner. The sum carries the reciprocal component index of the ambient group. The evaluation lemma follows by applying this finite sum of linear maps to a test.

`EmptyGeometry.value` computes this distribution when the list of GL factors is empty. It assumes identity parabolic geometry for empty presentations and the action laws at the given presentation. In this case `ResidualExtension.empty` also gives the action laws from residual extension and unit normalization.

* There is only one signed permutation of the empty list. Thus the word acts by the residual generator, whose operator is the scalar given by the residual pairing by `ActionLaws.residual`.
* Evaluation for the identity parabolic contracts the empty tensor product to the unit and gives an equivalence with the residual model. Linearity in the twisting operator, the identity twist formula and character invariance under this equivalence compute each twisted trace. The sum keeps every occurrence.
* The embedding of residual good places can permute equal blocks. Expanding a vector in the coordinate basis and applying `GoodFamily.gen_eq` to each term shows that padding leaves its central quotient class unchanged. This suffices for the pairing. Evaluating the packet distribution at the word component plus the Arthur element cancels the shift in the definition of the distribution in characteristic two.

This derives the empty case from the packet and operator conventions. It makes no comparison between different nonempty inducing data.
