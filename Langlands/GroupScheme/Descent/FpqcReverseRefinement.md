# Recovering actual solutions from an fpqc refinement

This module is the fpqc analogue of `Langlands.GroupScheme.Descent.FppfReverseRefinement`,
which in turn follows the étale module `Langlands.GroupScheme.Descent.ReverseRefinement`.
Here an fpqc cover is a morphism of schemes that is flat, quasi-compact and surjective.
All schemes lie in an arbitrary universe `u`.

- `Solution.descendIsoOfFpqc s t e he`: let `p : S ⟶ B` be flat, quasi-compact and
  surjective, let `s : Solution D` and `t : Solution E` be solutions of descent data
  `D : Datum p G` and `E : Datum p H`, and let `e : G ≅ H` be an isomorphism compatible
  with the data. The forward map is `s.descendHom t e.hom he` and the inverse is
  `t.descendHom s e.inv (he.inv e)`, both from the module `FpqcHomDescent`. The two
  composites are identities by the uniqueness lemma `descendHom_unique`: each composite
  and the identity solve the same recovery square for `𝟙 G` or `𝟙 H`.
  `baseChange_descendIsoOfFpqc` is the recovery square
  `p*(forward) ≫ t.iso = s.iso ≫ e`.

Now let `D : Datum p G` with `p : S ⟶ B` arbitrary, and let `q : V ⟶ S` be a map whose
composite `q ≫ p` is flat, quasi-compact and surjective. Let
`s : Solution (D.refine q)` be a solution of the refined datum, with descended group
`C = s.obj`.

- `fpqcRefinementComparison q s : p*C ≅ G`. On the cross overlap `W = V ×_B S`, the
  Library's `refinementSolutionOnCover` and `transitionSolution` are two solutions of
  the same datum along the second projection `r : W ⟶ S`. Their descended groups are
  `p*C` and `G`. The map `r` is a base change of `q ≫ p`, so it is again flat,
  quasi-compact and surjective, and `descendIsoOfFpqc` applied to the identity gives
  the comparison.
- `fpqcRefinementComparison_baseChange` describes the comparison on `W`. It is the
  square comparison `r*(p*C) ≅ v*((q ≫ p)*C)`, then `v*s.iso`, then the comparison
  `v*(q*G) ≅ (v ≫ q)*G`, then the transition of `D` from `v ≫ q` to `r`. Here `v` is
  the first projection `W ⟶ V`. `fpqcRefinementComparison_restrict` proves the same
  formula after pullback to any test scheme over `W`, using `pullbackComparison`
  naturality and associativity, `map_transition` and `squareComparison_pullback`.
  `fpqcRefinementComparison_local` applies this to the map into `W` given by a
  commuting pair.
- `fpqcRefinementComparison_transition`: for two maps `f, g` to `S` that share one
  `V`-coordinate, the comparison commutes with the transitions of `D` and of the
  canonical datum. The proof combines the local formula at both ends,
  `transition_comp` and `canonicalDatum_transition_squareComparison`.
- `fpqcRefinementComparison_compatible`: compatibility on the original overlap. Let
  `z : Z = V ×_B (S ×_B S) ⟶ S ×_B S` be the pullback of `q ≫ p` along the map to `B`.
  The previous item gives compatibility after `pullHom z`. Since `z` is flat,
  quasi-compact and surjective, `baseChange z` is faithful. This gives compatibility on
  `S ×_B S` after cancelling the endpoint comparisons.
- `fpqcSolutionOfRefinement q s : Solution D` has object `C`, isomorphism
  `fpqcRefinementComparison q s` and the compatibility above.

Neither surjectivity of `q` nor any affineness is needed. The proofs are those of
`FppfReverseRefinement`, with two changes. The fppf descent of homomorphisms is
replaced by the fpqc one of `FpqcHomDescent`. The inverse isomorphism is also descended
directly, where the fppf module instead reflects invertibility with
`isoOfFppfBaseChange`.
