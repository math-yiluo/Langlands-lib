# Three kinds of induction relations on local distributions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.7 (3)–(5), p. 135, gives three families of kernel relations. `JetRestrictions.inductionRelations` realizes their sum in the distribution coordinates of the local test spaces, which can include dual Haar lines. It uses the continuous local restrictions and pair actions of `JetRestrictions`.

* `induceAux` transposes an irrelevant restriction following the projection to the corresponding elliptic entry. Its full range contributes.
* `induce` transposes a specified occurrence of a relevant pair. A top occurrence just uses an elliptic projection. The second family takes the image of `zeroMean` for every such occurrence. `mem_zeroMean` identifies the domain as the distributions annihilating every averaged test.
* For any two occurrences of the same pair, the third family takes the image of `fixedDist` under the difference of the two induction maps. `mem_fixedDist` says that the distribution takes equal values on a test and all its translates under the pair automorphisms. Using one distribution for both inductions retains differences for two embeddings in the same elliptic datum.

The subspaces `fixedDist` and `zeroMean` are the preimages under evaluation of the invariant and complementary subspaces of the supported forms. The finite group acts on these forms because the actions descend continuously to the local test spaces. Thus both subspaces of forms lie in the range of evaluation.

`eval_induce`, `eval_induceAux` and `eval_induce_sub` compute the pairings by commuting restriction with localization. Applying evaluation to the three families therefore gives exactly `Diagram.relations` on the specified spaces of forms. `inductionRelations_eq` uses `relations_eq_iSup` and the transpose formula for each local equation to identify this space with the evaluated sum of the local equation images. Evaluation on distribution tuples is injective, which gives equality in the original distribution coordinates. This argument describes the relations independently of the image theorem for test transfer.
