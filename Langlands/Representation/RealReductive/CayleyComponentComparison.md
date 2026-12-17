# Comparing component sums by real classes of reflection products

This is a conditional counting argument for the transformed inductions of
Shelstad (1983), §3.7. Fix a coarsening from `S` to `P` whose regular element
lies in the closed chamber for `S`. Write `M` for the zero Levi of `P` and
`H` for its identity component. The inner induction is the induction on `M`
from `P.zeroLeviParabolic S hle` with the coefficient and inner parameter
of induction in stages.

For a finite family of commuting maps on a common Cartan of `H`, assume
`E` tests whether a composite of two subset products is realized in `M`.
Let `n` be the cardinality of the quotient. `IsReflectionLimitFamily` says
that each term of a family on `H` is a limit of discrete series on that
Cartan and that every root singular for its parameter has reflection equal
to one of the given maps. If no singleton is equivalent to the empty set,
realizing a singular reflection would realize the corresponding singleton.
Hence every term is fine, with its original Cartan and parameter.

Suppose the inner induction restricts to an orthogonal sum of this family.
For any full orthogonal decomposition into `m` irreducibles,
`card_reflection_classes_le_of_restrict` gives `n ≤ m` in either of two ways.

* If the restricted length exceeds `(n − 1) [M : H]`, use the index bound
  from `OrthogonalSumIndexCount`, counting multiplicities.
* If subset products select terms whose conjugacy under `M` implies equality
  of classes, choose one representative per class. The selected terms are
  pairwise nonconjugate, so `OrthogonalSumOrbitCount` gives the bound.

For an irreducible unitary coefficient and imaginary parameter in a group
of inner type, `hasFineInductionSum_of_reflection_classes` constructs a
full inner decomposition by `CayleyComponentLimits`. If the ambient
commutant has complex dimension at most `n`, `CayleyRefinement` lifts the
`m` terms by stages to irreducible transformed inductions. Their independent
orthogonal projections give the reverse bound. Thus the dimension and
length are both `n`.

On full real points `hasCayleyDecomposition_of_component_comparison` obtains
the ambient bound from a second restricted orthogonal sum with conjugate
blocks covered by at most `n` entries, using `OrthogonalSumOrbitBound`.
The component sums, reflection conditions and size hypotheses are inputs.
