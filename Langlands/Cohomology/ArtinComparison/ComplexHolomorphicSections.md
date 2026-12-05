# Scalar holomorphic functions on complex points

`complexHolomorphicSheaf` is a sheaf of commutative rings on `complexPoints Y`.
Its sections over an analytic open `V` are functions `V → ℂ` that locally agree
with ambient functions satisfying `IsComplexAnalyticAt`. The predicate
`IsComplexAnalyticAt` expresses a germ as a convergent analytic function of
finitely many evaluations of regular sections. Constants and pointwise sums
and products preserve this predicate. Restriction defines an algebra homomorphism
over `ℂ`, and `TopCat.LocalPredicate` gives gluing by pointwise agreement.

`complexZariskiOpen` is the analytic open of complex points belonging to an
algebraic open. `complexLocalValue_res` and `complexLocalValue_map` prove that
regular evaluation commutes with restriction and scheme pullback.
`IsComplexAnalyticAt.pullback` uses this compatibility to pull back the local
analytic presentation. For continuity, `continuousAt_complexLocalValue`
restricts to an affine chart and uses continuity of evaluation in the topology
on its complex points. `IsComplexAnalyticAt.continuousAt` then applies continuity
to the finite tuple of regular evaluations and its analytic function.

The construction implements the scalar-function description of the
holomorphic structure sheaf for smooth complex schemes. Its starting point is
the germ predicate in `NormalCrossingsBoundedExtension`. The description by
regular coordinates comes from the analytification of affine space, restriction
to closed subspaces, and gluing over affine opens in *SGA 1*, Exposé XII,
Théorème et définition 1.1 and its proof, printed pages 239–241. The sheaf here
consists of scalar-valued functions, so the construction encodes no nilpotent
structure on nonreduced analytic spaces.
