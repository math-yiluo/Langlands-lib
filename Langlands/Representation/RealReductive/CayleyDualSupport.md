# Counting transformed inductions by dual coroot evaluations

Let `L` be the integral involution giving complex conjugation in a common
monomial chart of the complex Levi Cartan centralizer, and let `a j` be
the anti-invariant coordinates of the coroots. For points `p x` of the
fixed dual torus indexed by `D`, `SupportsCorootFamily L a p` requires
distinct simultaneous evaluations for distinct indices. For each `j` some
`p x` must evaluate `a j` to `−1`. The index `x` may depend on `j`.
This isolates the support and distinctness properties used in the counting
argument of Shelstad (1983), §3.7.

`reflection_classes_of_dual_support` works with any such chart on the zero
Levi of `P` in a group of full real points. On a compact Cartan of the
identity component, take normalized noncompact root planes with pairwise
commuting first vectors. Their half-turns commute and their conjugation
cocycles are coroots evaluated at `−1`. The descent criterion of
`ParabolicLeviReflectionProductDescent` thus tests each subset product
by membership of its coordinate sum in `(1 − L)ℤʳ`. By
`reflectionProduct_realizationClasses_card`, real classes are fibres of the
subset sum modulo this lattice, and their number `n` is the size of the
simultaneous evaluation image of the fixed dual torus. A negative evaluation
excludes the singleton from the empty class by
`exists_fixed_dual_point_eval_eq_neg_one_iff`.

`hasFineInductionSum_of_dual_support` uses a coarsening in the closed
chamber, an irreducible unitary coefficient, and an imaginary parameter.
Assume the inner induction restricts to an orthogonal sum of limits whose
singular reflections are among these generators. As in
`CayleyComponentComparison`, either the restricted length exceeds `n − 1`
times the component index, or subset products select terms whose conjugacy
implies real realization of the composite. Assume also that the ambient
commutant has complex dimension at most `Nat.card D`.

The map from `D` to the evaluation image is injective. The image is finite
because `n` counts classes of subsets of a finite family. Consequently the
ambient commutant dimension is at most `n`. The comparison theorem gives
an orthogonal sum of `n` irreducible transformed inductions with fine basic
data and proves that the dimension equals `n`. This forces the injection
to be surjective, and the length is `Nat.card D`. The proof does not require
that the chosen points form a subgroup. Construction of the points and the
restricted sum, and the analytic upper bound, are separate hypotheses.
