# Evaluation of the specialized group in all frames

This module contains a derived construction for the homomorphism
$J_a \to J^\flat_a$ of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §4.8, Corollary 4.8.1, p. 68 (the global form of
Proposition 3.8.2). In the corollary, $J^\flat_a$ is the subgroup of fixed points of
the diagonal action of $W$ on the Weil restriction
$\prod_{\tilde X^\flat_a/\bar X}(T\times_{\bar X}\tilde X^\flat_a)$ from the
normalized cameral curve. The module builds a map from the specialized
centralizer into a power of restricted unit groups of a cover. It also proves the
two properties used to factor this map through the fixed points: its
character formula on the sheets of the cover and its invariance under the
induced deck action. The module `ComponentFixedMap` performs the factorization.

## Evaluations in all frames

`RegularTorusFrame.widen` sends a frame over an open `rs` of the base to the
same frame over the whole base `⊤`.

`TorusEvaluation X π P J₀ M a` is the evaluation data. Let `V` be a test over
the curve of the family and take a frame over `⊤` of the specialization of `V`
along the parameter `a`, that is, a toral lift together with an outer frame.
The evaluation gives a group homomorphism from the `V`-points of
`centralizer X J₀ a` to the homomorphisms from the characters `M` to the units
on `V`, natural in the test. It differs from `RegularTorusChart` in two ways.
The frames need not lie over the regular open, and the homomorphism need not
be an isomorphism.

- `TorusEvaluation.Extends T₀`: on every frame over `rs` the evaluation of the
  widened frame is the chart `T₀.chart` of a regular torus chart `T₀`.
- `TorusEvaluation.RespectsDeck δ Z α hπ`: moving a frame by `q`
  (`RegularTorusFrame.move`) changes the evaluated character by
  `(weylLift δ q).weightEquiv`. This is the convention of
  `RegularTorusChart.RespectsDeck`.

`range_subset_regularOpen_top` records that every test lies over the regular
open of the whole base. So `RegularTorusFrame.ofLift` gives a frame over `⊤`
for every lift to the cover.

## The map to the power

Fix a scheme `Z` with a morphism `ν` to the split cameral cover and let `p` be
its composite to the curve. Fix a restricted unit group `E : UnitRestriction p J`,
power coordinates `U₀ : PowerCoordinates J K I` and characters `χ : I → M`.

`UnitRestriction.evaluationMap ν E U₀ ev χ : centralizer X J₀ a ⟶ K` is built
on points. Let `V` be a test. Its base change to `Z` is again a test over the
curve, and it carries the tautological lift to `Z`. That lift gives a frame
over `⊤`. For each `i`, evaluating `χ i` in this frame on the pulled-back
point is a unit on the base change. Through `E.points` this unit is a
`V`-point of `J`. Composing with `U₀.single i` and taking the product over `i`
gives a `V`-point of `K`. Naturality in `V` follows from the naturality of the
evaluation and of `E`. `homOfPoints` then gives the morphism of group schemes.

`sheetValue_evaluationMap`: take a lift `l` of a test `V` to `Z`. The
`i`-th coordinate of the image, evaluated on the sheet of `l`, is the
evaluation of `χ i` in the frame `RegularTorusFrame.ofLift` of `l`. The proof
restricts the defining unit along the section of the base change given by
the sheet and uses the naturality of the evaluation.

From now on `χ i` is the coordinate character of a cocharacter basis `b`,
`R.toPerfPair.symm (b.coord i)`. This is the convention of
`UnitRestriction.IsChartMap`.

`isChartMap_evaluationMap`: if the evaluation extends `T₀`, the map satisfies
`E.IsChartMap ν U₀ b T₀`. On a regular lift `l`, `sheetValue_evaluationMap`
gives the evaluation in the frame of `l` over `⊤`. This is the widening of
the regular frame `ofLift ν hr l`, so `Extends` identifies it with the chart
of `T₀`.

## Invariance under the induced action

Let `σ` be an action of a group `G` on `Z` over the curve, and let
`iG : G →* R.weylGroup ⋊ Θ` be a homomorphism such that `ν` intertwines `σ g`
with `splitCameralAction X a π F α hπ (iG g)`. Let
`ρ = (cameralRepresentation δ).comp iG`.

- `weightEquiv_coord` (private): the character
  $\sum_j \langle\chi_i,\rho(q) b_j\rangle\,\chi_j$, transported by
  `(weylLift δ q).weightEquiv`, equals $\chi_i$. To prove it, pair both sides
  with a cocharacter $n$. `cameralRepresentation_dual` turns the left side into
  the $i$-th coordinate of $\rho(q)\rho(q)^{-1}n$.
- `sheetValue_induced` (private): on the sheet of a lift, the $i$-th
  coordinate of the translate of a point of `K` by
  `E.inducedAction σ U₀ b ρ g` is
  $\prod_j c_j^{\langle\chi_i,\rho(g)b_j\rangle}$. Here $c_j$ is the value of
  the $j$-th coordinate on the `g`-translated sheet `deckSheet σ hl g`. The
  proof expands the matrix of the induced action, as in `sheet_sum_action`.
- `evaluationMap_act`: if the evaluation respects deck translations, then
  `evaluationMap ν E U₀ ev χ ≫ (E.inducedAction σ U₀ b ρ g).asHom` equals
  `evaluationMap ν E U₀ ev χ` for every `g`.

Proof of `evaluationMap_act`. By `CommGroupScheme.hom_ext_points` and
`power_sheet_ext` it suffices to compare the coordinates on the sheet of every
lift `l` of every test. `sheetValue_induced` rewrites the left side through
the values on the translated sheet. The translated sheet is the sheet of the
lift `l ≫ σ g⁻¹`, and `sheetValue_evaluationMap` turns these values into
evaluations in the frame of that lift. By `ofLift_move` and the
intertwining hypothesis, this frame is the move of the frame of `l` by `iG g`.
The product of powers of evaluations is the evaluation of
$\sum_j \langle\chi_i,\rho(g) b_j\rangle\,\chi_j$. `RespectsDeck` and
`weightEquiv_coord` then give the evaluation of $\chi_i$ in the frame of `l`.
By `sheetValue_evaluationMap`, that is the right side.

This module takes the evaluation as data. It does not construct an
evaluation for a given centralizer.
