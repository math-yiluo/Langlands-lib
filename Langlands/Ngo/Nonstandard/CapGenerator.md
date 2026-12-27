# Ordinary cohomology of lifted cap generators

Let $X$ be a scheme with Noetherian underlying space, and use the
constructible derived category with the coefficients of `Geometry.Perverse`.
Consider an action map $c:H\otimes A\to A$ and a morphism
$a:\mathbf{1}[1]\to H$. This is the shifted unit construction of the
degree-lowering operators used in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§7.4.6–7.4.9. The comparison here needs neither the
existence of lifts of arbitrary classes nor the action axioms on $c$.

`derivedCap.classMap` takes the degree minus one cohomology class of
$a$ using the single object and `capSourceIso`. Its source is the
regular module. `derivedCap.classMap_action` says that inserting this
class into `capCohomology c m` agrees with the map from $H^m(A)$ to
$H^{m-1}(A)$ induced by `capGenerator` via the shift isomorphism.
`derivedCap.classMap_stalk` gives the same equality after evaluating at
any geometric stalk, with the explicit `capStalkShift` of `LocalCapLift`.

The proof transports the tensor shift constraint through the inclusion
of the full subcategory. For the inverse constraint it cancels the
forward one and uses its compatibility with the inclusion. Naturality
then identifies the map from $A[1]$ in the ambient category. The
adjunction computation of `CapInsertion` moves the target shift back to
the source, where `CapDerived.insert_eq` computes the action. Evaluating
on stalks uses the formula for the shift sequence of a composite.
