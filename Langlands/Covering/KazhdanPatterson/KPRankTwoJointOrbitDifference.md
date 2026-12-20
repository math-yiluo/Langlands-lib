# A single weighted place in an orbital comparison

`OrbitWeightAt` means that a real weight on the global norm-one orbit agrees on all adelic conjugators with a weight on the indicated local quotient. `InvariantOrbitMeasure` combines regularity with right translation invariance. `JointOrbitComparison` records two factorizations on the orbit of $x$, Weyl support in $S$ for both $x$ and $y$, and unweighted matching for such local measures. There is one comparison for the joint infinite test and one at each selected finite place.

The two difference theorems apply when the measures also satisfy `JointOrbitEvaluation`. They evaluate the weighted linear integral minus the weighted covering integral, with Weyl factors from $x$ and $y$ respectively.

* For an infinite place, `infinite_difference` multiplies the difference of the two weighted archimedean factors by all finite linear factors and the common tail scalar.
* For a place $v$ in $S$, `finite_difference` multiplies the difference of the two weighted factors at $v$ by the unweighted linear archimedean factor, all remaining finite linear factors and the same scalar.

The proof applies the common evaluation rule separately on each side. At infinity it multiplies the joint function by the weight on the chosen coordinate. At a finite place it updates the family of functions at that place, splitting off the corresponding term in both the original and the integrated products. Unweighted matching identifies all untouched factors. Distributivity gives the claimed identities, including when a common factor vanishes. This is an algebraic consequence of the product formula, with no interchange of subtraction and integration.
