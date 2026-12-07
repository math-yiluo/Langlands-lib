# Coordinates in holomorphic frames

This module collects the coordinate calculus for frames of a finite locally
free analytic algebra `s : complexHolomorphicSheaf R ⟶ A` on the complex
points of a complex scheme `R`. It also proves that an algebraic frame atlas,
as defined in `ProperGAGAFrames`, can be refined to an atlas whose
multiplication and unit have regular coordinates, provided the global-section
comparison `ProperAlgebraicCocycleSectionsStatement` holds.

## Analytification of regular functions

- `complexAnalytification_injective`: on a smooth complex scheme, a regular
  function on an open `U` that vanishes at every complex point of `U` is zero.
  The proof uses two facts: `R.left` is reduced
  (`SmoothReducedProof.isReduced_of_smooth_over_field`), and its complex
  points are dense (`hasDenseRationalPoints_of_smooth_of_isSepClosed`). So
  the basic open of a nonzero function contains a complex point, where the
  function's value is nonzero.
- `complexAnalytification_restrict_of_le`: analytification commutes with
  restriction to a smaller open, for any choice of the inclusion morphism
  of the corresponding complex opens. It states the Library lemma
  `complexAnalytification_restrict` in the other direction, which is the
  form used for rewriting here.

## Linear combinations of a frame

`analyticScalar s W` is the ring homomorphism from holomorphic functions on
`W` to `A(W)` given by `s`. `analyticSectionLinearCombination_eq` writes a
combination of a frame as `∑ k, analyticScalar s W (c k) * e k|_W`. The
lemmas `analyticSectionLinearCombination_restrict`, `_add`, `_smul`,
`_single`, `_sum`, `_comp` and `_mul` record how combinations behave under
restriction, addition, scalar multiplication, basis vectors and sums. They
also cover combinations of combinations, and products, given the products of
the frame elements. `IsAnalyticAlgebraFrame.ext` says that coordinates in a
frame are unique: two coefficient families with the same combination of the
frame are equal.

## Transition matrices form a cocycle

- `AlgebraicFrameAtlas.frame_eq_of_le` restricts the relation `frame_eq` to
  any open contained in an overlap.
- `AlgebraicFrameAtlas.isRegularMatrixCocycle`: on a smooth scheme, the
  transition matrices satisfy `IsRegularMatrixCocycle`. Both cocycle
  identities hold for the analytifications, because coordinates in a frame
  are unique. They then descend to regular functions by
  `complexAnalytification_injective`.
- `regularMatrixRestrict_*` give the behaviour of restricted matrices under
  products, identities, transposes, Kronecker products and composition of
  restrictions.
- `dualCocycle g` is the cocycle `(g b a)ᵀ`. `IsRegularMatrixCocycle.dual`
  shows that it is again a cocycle, and `IsRegularMatrixCocycle.kronecker`
  shows the same for Kronecker products of cocycles. These are the
  transition matrices of the dual and tensor product of the corresponding
  locally free sheaves.

## Structure constants

On `opens a`, `mulHol a l m` lists the holomorphic coordinates of
`frame a l * frame a m` in the frame `frame a`, and `unitHol a` lists the
coordinates of `1`. Both exist and are unique because `frame a` is a frame
(`mulHol_spec`, `unitHol_spec`). `mulHol_transform` and `unitHol_transform`
show how they change between two opens of the atlas. Let `g` be the
transition cocycle and `mulCocycle` the Kronecker product
`dual g ⊗ dual g ⊗ g`. Then `isHolomorphicCocycleSection_mulHol` says that
the structure constants form a holomorphic section of `mulCocycle`, and
`isHolomorphicCocycleSection_unitHol` says that the unit coordinates form a
holomorphic section of `g`. These are the transition laws of holomorphic
sections of `E^∨ ⊗ E^∨ ⊗ E` and of `E`, where `E` is the locally free sheaf
with transition matrices `g`.

## Refining an atlas

- `AlgebraicFrameAtlas.restrict` restricts an atlas to a subfamily of opens
  that still covers.
- `AlgebraicFrameAtlas.exists_finite_subcover`: the underlying space of a
  proper complex scheme is quasi-compact, so finitely many opens of the atlas
  suffice.
- `AlgebraicAlgebraAtlas s` extends `AlgebraicFrameAtlas s`. It has finitely
  many opens, and regular functions `mulCoeff a l m` and `unitCoeff a k`
  whose analytifications are the coordinates of `frame a l * frame a m` and
  of `1` in the frame (`mul_eq`, `one_eq`).
- `AlgebraicFrameAtlas.nonempty_algebraicAlgebraAtlas`: on a smooth proper
  complex scheme, `ProperAlgebraicCocycleSectionsStatement` turns every
  algebraic frame atlas into an `AlgebraicAlgebraAtlas`. The proof first
  passes to a finite subcover. It then applies the hypothesis twice, to the
  structure constants as a holomorphic section of `mulCocycle`, and to the
  unit coordinates as a holomorphic section of
  `g`. This gives regular functions with the required analytifications.

## Sources

This is the step in the proof of SGA 1, Exposé XII, Théorème 4.4, where the
algebra structure of a finite locally free analytic algebra is shown to be
algebraic. Multiplication and unit are sections of
`Hom(E ⊗ E, E) = E^∨ ⊗ E^∨ ⊗ E` and of `E`, and GAGA for global sections
(Serre, GAGA, n° 12, Théorème 1; SGA 1, XII, Corollaire 4.3 with `p = 0`)
makes them algebraic. Here these sections are written in coordinates over an
atlas.
