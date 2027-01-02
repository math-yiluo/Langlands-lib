# Compact cycle maps from a first derived value

Let the ambient group have inner type and let $Q$ be a theta-stable
parabolic. Suppose $W$ is an irreducible Levi pair module with specified
infinitesimal character $\chi$ admitting a Harish-Chandra parameter on a
split Cartan that is imaginary on the derived part. Resolve the standard
input of $W$ by injectives, take the right adjoint complex for the
standard pair map and suppose this complex is exact below $n$, with
cohomology $Y$ in degree $n$.

Given a nonzero pair map from a module $X$ of specified infinitesimal
character into $Y$, `first_compactCycleMap` gives the following alternative
for the nilradical coinvariant complex `Q.nilComplex X`.

* In some degree $m<n$ there is a `CompactCycleMap` to a Levi compact
  type satisfying `MeetsGradingBound`.
* In degree $n$ there is a `CompactCycleMap` to each Levi compact type
  occurring in $W$.

These maps use the inverse nilradical determinant on the source, kill
boundaries and map cycles onto the chosen type.

Apply `first_nilHomology_submodule`. In the lower degree case the
untwisted homology contains a nonzero Levi submodule of character
$\chi$. Apply `exists_compactType_of_character` there and compose the
resulting embedding with the inclusion into untwisted homology. In the
other case there is a nonzero arrow from homology to the standard input.
`untwistedArrow` retains its underlying linear map and removes the
determinant from both sides. The group factors cancel by multiplicativity
and the two infinitesimal trace terms cancel by subtraction. The resulting
Levi arrow onto $W$ is surjective by irreducibility. In either case take
a compact projection using `exists_surjective_intertwiner_of_occursIn`
and apply `compactCycleMap_of_projection`.

This internal deduction supplies compact tests for the summand comparison
in Vogan, *Representations of Real Reductive Lie Groups* (1981), Theorem
6.6.15, printed pp. 420–421. The alternative alone does not exclude
lower-degree maps.
