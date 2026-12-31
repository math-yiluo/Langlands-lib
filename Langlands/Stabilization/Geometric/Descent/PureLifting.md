# Simultaneous lifting of local cocycles

`lift_cocycles` starts with a component over a number field, a map of
closures at each place and an arbitrary family of local simply connected
cocycles. It constructs a locally constant global cocycle whose restrictions
are cohomologous to these cocycles in the simply connected group. This is
the lifting condition used by `TupleSystem.nonempty`. Consequently
`exists_tuples` supplies a tuple system on the projected local quotients
given real-place detection of projected classes and the derived inclusion.

The construction converts between the finite-cover and Galois formulations
of cohomology. For a scheme cocycle on a cover and a geometric point of that
cover, `evalAt` evaluates the cocycle at the point and its Galois translate.
A twist gives an equivalence of the evaluations with witness the inverse
value of the twisting cochain. Two choices of point give equivalent
evaluations by `Cocycle.cohomologous_refine_maps`. The pullback adjunction
and Galois equivariance of the closure map identify the restriction of a
global evaluation with evaluation at the induced point of the local cover.
Thus `equivalent_of_cover` compares a restricted cocycle with a local
geometric cocycle after any refinement to the local cover.

Use the splitting field of $X^2+1$ as a common cover. At every real place
its tensor product with the completion contains a square root of $-1$,
giving a morphism from the base-changed cover to the spectrum of the local
algebraic closure. Realize each prescribed cocycle geometrically using
`finiteCocycle` and refine along this morphism. The surjectivity part of
`simplyConnectedRealPlacesCohomology` gives a global scheme cocycle over a
finite extension and the desired local comparisons after refinement.
Evaluate it using the normal closure of that extension inside the chosen
global algebraic closure. Factoring through this finite Galois level gives
local constancy by `NumberFieldHasseKernelGaloisLevel.isLocallyConstant_value_refine`.
The cocycle equation follows from `GaloisCocycle.value_mul`.
The cover comparison proves the assertion at real places. At finite and
complex places both cocycles are equivalent to the neutral cocycle by the
vanishing results of `PureClasses`.
