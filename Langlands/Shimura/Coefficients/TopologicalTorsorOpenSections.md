# Associated sections over an open with a section of a topological torsor

Let `Y : Action X.LocalHomeomorphOver G` be a `G`-object of local homeomorphisms over a
topological space `X` and let `O` be an open of `X`. Write `W` for `O` viewed as an object
of the local-homeomorphism site and `Z = Y.V ⨯ W` for the product, whose underlying space
is the preimage of `O` in `Y.V`.

## Restricting the torsor to an open

- `productDeckAction` is the action of `G` on the space of `Z` through the first factor,
  `productDeckActionContinuous` says that each element acts continuously, and
  `productDeckAction_fst` and `productDeckAction_snd` compute the two projections of a
  translate: `g` acts by `Y.ρ g` on the first coordinate and fixes the second.
- `productOpenProjection_eq`: the two projections of `Z` have the same image in `X`.
- `productOpenProjection_surjective`: if `Y.V → X` is surjective, so is `Z → W`.
- `productOpenProjection_fibresSimplyTransitive`: if `G` acts simply transitively on the
  fibres of `Y.V → X` (`FibresSimplyTransitive Y`), it acts simply transitively on the
  fibres of `Z → W`.
- `productOpenProjection_isCoveringMap`: under both hypotheses `Z → W` is a covering map.
  The proof applies the criterion `isQuotientCoveringMap_of_isLocalHomeomorph`, which
  combines a surjective local homeomorphism with a simply transitive fibre action.

## Sections and evaluation

Fix a commutative ring `R`, a `G`-module `M` over `R`, and a continuous section
`s : C(O, Z)` of the projection, with `h : pr ∘ s = id`.

- `topologicalAssociatedSectionsTrivialization` identifies the sections over `W` of the
  associated sheaf `(constantAssociatedFunctor J Y).obj M` with the `R`-module of locally
  constant functions `O → M.V`. It composes `constantTopologicalAssociatedSectionsIso`
  (sections are equivariant locally constant functions on `Z`) with
  `equivariantLocallyConstantSectionsTrivialization` (restriction along `s`). The lemma
  `topologicalAssociatedSectionsTrivialization_hom_apply` says that the image of a section
  `t` takes the value `constantAssociatedSectionFunction R Y M W t (s x)` at `x : O`.
- `topologicalAssociatedSectionsEvaluationIso`: if `O` is preconnected, then for every
  point `x` of `Z` evaluation at `x` is an isomorphism from these sections to `M.V`.
  `topologicalAssociatedSectionsEvaluationIso_hom_apply` states that it is literally
  evaluation of the associated equivariant function at `x`. The underlying linear
  equivalence is `equivariantLocallyConstantSectionsEquivAt`.
