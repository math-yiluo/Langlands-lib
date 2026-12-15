# Right adjoints and enough injectives for pair modules

`ModuleRep.rightAdjointExistence` proves that restriction along any geometric map of Harish-Chandra pairs has right adjoint values in the sense of `CohomologicalInduction`. `ModuleRep.injectiveEmbedding` proves that every module embeds into an injective one. The groups, Lie algebras and module spaces all belong to `Type 0`. This is a direct construction from the universal properties used to define cohomological induction, including the two restriction adjunctions for a theta-stable parabolic.

## A space of coefficients

For a pair with group $K$ and Lie algebra $L$, use words with letters in the disjoint union of $K$ and $L$. In a module $T$ let $A_T(w)$ apply the letters successively, starting on the left. For a fixed complex vector space $W$ and allowed linear maps $f:T\to W$, form all functions

$$ w\longmapsto f(A_T(w)x),\qquad x\in T.$$

`WordModel.Tests` requires some allowed map and closure under sums of maps on binary products. The functions therefore form a subspace of a single small function space even though the module $T$ may vary. Prefixing a letter acts on a function by applying that letter to $x$. Consequently the group and Lie identities and the adjoint compatibility follow from those in $T$. Each orbit span is contained in the image of a finite-dimensional orbit span. Continuity and the tangent derivative identity follow by pulling linear functionals back to $T$.

Evaluation at the empty word recovers $f$ on the coefficient map from $T$. Conversely, if an intertwiner has this evaluation, its value on every word is forced by repeatedly moving the first letter to the argument. This proves `WordModel.Tests.lift_unique`.

## Two choices of maps

For a geometric pair map and a module $D$ of its source pair, allow precisely the maps from restricted target modules to $D$ intertwining the source actions. The evaluation then intertwines the source actions, and unique lifting gives the required adjunction.

For the embedding theorem, allow all linear maps into the underlying space of $D$. Lifting the identity embeds $D$, since evaluation is its left inverse. To extend an intertwiner across an injection, compose it with evaluation, extend the resulting linear map by a linear left inverse to the injection, and lift. Uniqueness of lifting on the original submodule proves the extension identity.
