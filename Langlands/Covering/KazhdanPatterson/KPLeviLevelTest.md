# Spherical factors and the range of a cut integral

`RestrictedProductCocycleData.fixed_liftedLevelAway` concerns a Hilbert vector
with continuous orbit in the adelic topology. Suppose that every single-place
lifted level outside a set fixes the vector. For any family of lifts trivial
on the set, truncate the family to a finite set of coordinates, replacing all
other entries by the identity. Induction on the finite set shows that its
image fixes the vector. The truncations converge in the ordinary product of
the levels. The structure map to the restricted product and the quotient map
to the adelic cover are continuous, so the full product fixes the vector.
`AdelicUnitaryAction.fixed_outsideLift` applies this argument to the union of
`V` and the infinite places.

`AdelicUnitaryAction.HasCutAction` requires that the action factor through a
homomorphism `q` into a group `G`, with continuous orbits on `G` and trivial
action of the central elements in a subgroup `Γ`. The given operator must
integrate the central test's cut against that action and the given measure.

`HasCutAction.fixed` assumes a complete Hilbert space, a surjective `q`, a
locally compact second-countable Hausdorff topological group `G` with its
Borel measurable structure, discrete `Γ`, a two-sided Haar measure on `G`
and a Haar measure for the central average. The full average factors by
`HasKPTestProduct` along the composite of the adelic cover map with `q`, and
its factors belong to a pair satisfying `HasOutsideUnits V`. At each finite
place outside `V`, `HasOutsideUnits.cover` gives the left symmetry of the
local factor and `HasKPTestProduct.fixed` transfers this symmetry to the
image of the cut integral. Thus `fixed_outsideLift` gives the full outside
invariance used by `HasDenseSections.leviTerm` and `IsUniformOutside.diffuse`.
