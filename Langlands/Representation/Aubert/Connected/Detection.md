# Detecting zero objects and presenting objects by inductions

Fix a support size $t$ for the connected rational point group. This module supplies the faithful right adjoints and regular epimorphic counits needed for the lifting argument motivated by Cheng–Kaletha, arXiv:2607.10660v1, proof of Proposition 3.8.3, pp. 42–43.

`jacquet_detects_zero` uses `rationalAubertRank_zero` for the whole family of subsets of size $t$. The change from the literal Levi to the Levi scheme chart leaves the carrier unchanged. The proof extracts the zero identity on that carrier from the zero object hypothesis in the full subcategory.

For `oppositeJacquet_detects_zero`, start with any standard subset $K$ of size $t$. Its associated subset $J$ has the same size and its own associated subset is $K$. A lift of the longest representative for $J$ gives the equivalence of vanishing of the opposite Jacquet module at $J$ with vanishing of the standard one at $K$, by `associatedOppositeJacquet_subsingleton_iff`. Thus the same detection theorem applies. This argument retains all associated subsets. It also applies at $t=0$ and when the indexing family is empty.

`faithfulPiOfDetectsZero` tests the image of the difference of two morphisms with equal images under all the functors. Each component has both adjoints, so is additive and preserves the epi and mono in the image factorization. Their composite maps to zero, hence the image object maps to zero in every component. Joint detection kills the image and the difference vanishes.

Both Jacquet tuples are therefore faithful. They reflect isomorphisms since faithfulness reflects epis and monos and the source is abelian. Each counit of the corresponding second adjunction is epic by faithfulness of its right adjoint. `secondSumPresentation` and `oppositeSecondSumPresentation` give regular epi structures on these counit components, using the abelian rank category.
