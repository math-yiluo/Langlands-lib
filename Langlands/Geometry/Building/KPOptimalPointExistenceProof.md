# Proof of the existence of rational optimal points (KP §13.4)

The theorem
`Langlands.Geometry.Building.AffineRootSystem.optimalPointExistence.{u, v}`
proves the published proposition
`Langlands.Geometry.Building.AffineRootSystem.OptimalPointExistenceStatement.{u, v}`.
The universes of the translation space `V` and of the torsor `A` stay
arbitrary and independent. The hypotheses are those of the statement, namely
`IsAffineRootSystemWithRankZero Ψ`, some positive rational period
`r ∈ rationalRootPeriods Ψ`, a regular point `c`, and a nonempty `Finset S`
contained in `positiveRootsBelowPeriod Ψ c`. The proof unpacks the period and
applies the main theorem of the module.

## Main theorem

`IsAffineRootSystemWithRankZero.exists_isOptimalPointFor hΨ hr hc hS hSsub`
gives `x : A` with `IsOptimalPointFor Ψ c S x`. In other words, `x` lies in
`facetClosure Ψ c`, the minimum of the roots of `S` at `x` is at least its
value at any point of `facetClosure Ψ c`, and every root of `Ψ` takes a
rational value at `x`. The period `r` is only used to build rational
coordinates. The least period `rootPeriod Ψ` enters only through the
hypothesis `S ⊆ positiveRootsBelowPeriod Ψ c`, and this hypothesis is used
only to get `S ⊆ Ψ` (`positiveRootsBelowPeriod_subset`).

The proof has four steps.

1. **Coordinates.** Let `R := hΨ.rationalRootFrame hr` (module
   `KPRationalRootFrame`). By `RationalRootFrame.apply_fromCoordinates`, each
   root `ψ ∈ Ψ` satisfies
   `ψ (R.fromCoordinates y) = R.rootConstant ψ + ∑ i, R.rootCoefficient ψ i * y i`
   for `y : Fin (Module.finrank ℝ V) → ℝ`. The constant and the coefficients
   are rational. The helper `RationalRootFrame.apply_fromCoordinates`
   states this for a root given together with its membership proof.
2. **The closed chamber as a rational polyhedron.** Let `T` be the finite set
   of simple affine roots of `facet Ψ c`, a `Finset` by
   `finite_simpleAffineRoots`. Its elements are roots
   (`simpleAffineRoots_subset`). Let the polyhedron `P` have one row
   `−∑ i, a_i y_i ≤ a_0` for each `ψ ∈ T`, where `a_i` and `a_0` are the
   frame coefficients and constant of `ψ`.
   `RationalRootFrame.mem_rationalPolyhedron_iff_forall_nonneg` shows that
   `y ∈ P` iff every `ψ ∈ T` is nonnegative at `R.fromCoordinates y`. By
   `mem_facetClosure_iff_simple_nonneg` (module `AffineChamberSimpleCone`)
   this holds iff `R.fromCoordinates y ∈ facetClosure Ψ c`.
3. **Compactness and nonemptiness.** Let `e := R.fromCoordinates.symm`.
   Then `P` is the image `e '' facetClosure Ψ c`, which equals
   `facetClosure (transportedRoots e Ψ) (e c)` by
   `image_facetClosure_transportedRoots`. The transported roots satisfy the
   same axioms (`IsAffineRootSystemWithRankZero.transport`). The coordinate
   space `Fin (Module.finrank ℝ V) → ℝ` is a finite-dimensional normed space,
   so `IsAffineRootSystemWithRankZero.isCompact_facetClosure` applies there
   and shows that `P` is compact. The polyhedron contains `e c`, because
   `c ∈ facetClosure Ψ c` (`mem_facetClosure_self`).
4. **Max–min and rationality.** Index the affine functions by `S` and give
   `ψ ∈ S` its frame coefficients and constant. The result
   `exists_ratCast_maxMin_rationalPolyhedron` (module
   `Langlands.Analysis.RationalPolyhedronMaxMin`) then gives `q` with
   rational coordinates in `P`. For every `y ∈ P` it gives some `k ∈ S` with
   `k (R.fromCoordinates y) ≤ ψ (R.fromCoordinates q)` for all `ψ ∈ S`. Put
   `x := R.fromCoordinates q`. Step 2 puts `x` in `facetClosure Ψ c`.
   `RationalRootFrame.isRationalPoint_fromCoordinates` makes `x` a rational
   point. For `y ∈ facetClosure Ψ c`, apply the max–min property to `e y`.
   Since `R.fromCoordinates (e y) = y`, this gives the max–min condition in
   the form of `isOptimalPointFor_iff`: there is `φ ∈ S` with `φ y ≤ ψ x`
   for all `ψ ∈ S`.

## Source and comparison

The statement is the existence assertion after Definition 13.4.2 in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), printed
pp. 472–473 / PDF pp. 503–504. The authors' corrections of 1 November 2024
do not change §13.4 (Chapter 13, PDF p. 49). The book enumerates `S` as `ψ_1, …, ψ_m`. It cuts the
closed chamber into the compact polyhedra
`C_i = {x ∈ C̄ | ψ_j(x) − ψ_i(x) ≥ 0 for all j}` and notes that their
vertices are rational points. It maximizes `ψ_i` on `C_i` with maximum
`c_i`, and takes a vertex of `C_j` with `c_j` maximal.

The Lean proof follows the same decomposition with the following
adaptations.

- The closed chamber is described by its simple affine roots, as in the
  book's `C̄ = {x | ψ(x) ≥ 0 for all ψ ∈ Δ}`. The Library proves this
  description as `mem_facetClosure_iff_simple_nonneg`, with simple roots in
  the sense of the Library's `simpleAffineRoots`.
- Compactness of the closed chamber is the Library's
  `IsAffineRootSystemWithRankZero.isCompact_facetClosure`, transported to
  coordinates.
- Vertices are replaced by rational extreme points. A rational point is a
  point at which every root has a rational value. Rational coordinates in
  the frame of `KPRationalRootFrame` give such a point.
- Empty pieces `C_i` are discarded explicitly
  (`Langlands.Analysis.RationalPolyhedronMaxMin`).

The proof does not single out a canonical optimal point, compute the maximum
value, or treat Lemma 13.4.4. No external code is adapted.
