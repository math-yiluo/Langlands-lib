# Local normalized orbital bounds on a centralizer slice

Throughout, `F` is a nonarchimedean local field of characteristic zero and `A` is a
finite-dimensional `F`-algebra with a ring topology. For `x ∈ A` write `C_A(x)` for
its associative centralizer and `H_x ≤ Aˣ` for its stabilizer under conjugation. When
`C_A(x)` is commutative, `cartanOrbitalPoint` sends the coset of `g` in `H_x \ Aˣ` and
`y ∈ C_A(x)` to `g⁻¹ y g`. The weight `adjointEtaWeight` is the square root of the
absolute value of Harish-Chandra's coefficient `η`, and an element is regular when it
lies in `regularSet F A`.

## The two predicates

`NormalizedCartanOrbitalBoundFor F A`, for a Borel structure on `Aˣ`, is the bound on
the entire regular part of every fixed Cartan of `A`. It quantifies over every regular
`x ∈ A` with commutative centralizer, every Borel structure on the quotient
`H_x \ Aˣ`, every Haar measure on `Aˣ`, every right-invariant Haar measure on `H_x`,
every measure `ν` on the quotient compatible with these two in the sense of
`IsCompatible`, and every Schwartz–Bruhat function `f` on `A`. It asserts a constant
`b ≥ 0` such that the weight of `y` times the norm of the integral of `f (g⁻¹ y g)`
against `ν` is at most `b` for all `y ∈ C_A(x)` regular in `A`.

`LocallyBoundedNormalizedCartanOrbitals F x hC ν s` is the local form at a point `s`
of one Cartan for one specified measure. Its data are an element `x` with commutative
centralizer, a measure `ν` on the quotient `H_x \ Aˣ`, and a point `s ∈ C_A(x)`; the
predicate itself imposes no regularity on `x` and no compatibility on `ν`. It asserts
that for each Schwartz–Bruhat function `f` on `A` there are a constant `b ≥ 0` and a
neighborhood of `s` in `C_A(x)`, both depending on `f`, such that the same normalized
inequality holds for every `y` in the neighborhood that is regular in `A`.

## The transfer theorem

`locally_bounded_normalizedCartanOrbitals_of_slice` derives the local predicate in `A`
from the full predicate in a centralizer. Its hypotheses are as follows.

* `A` is a finite-dimensional semisimple algebra over the characteristic-zero
  nonarchimedean local field `F`, with its module topology, which is Hausdorff,
  locally compact and totally disconnected. The unit group `Aˣ` is locally compact,
  second countable, Hausdorff and totally disconnected with its Borel structure.
* `B = C_A(S)` is the centralizer of an element `S ∈ A`. It is closed in `A`, is a
  semisimple ring, and carries its module topology as a topological ring; `Bˣ` is
  locally compact and second countable with its Borel structure. The submodule `B`
  and the range of `ad S` are complementary in `A`.
* `NormalizedCartanOrbitalBoundFor F B` holds.
* `U ⊆ B` is clopen, its saturation under conjugation by `Aˣ` is clopen in `A`, and
  `U` is invariant under conjugation by `Bˣ`. The conjugation map `Aˣ × U → A` is
  open. Every unit of `A` conjugating one point of `U` to another lies in `B`. For
  each `y ∈ U` the map `a ↦ y a - a y` is injective on the range of `ad S`.
* `x ∈ A` has commutative centralizer contained in `B`, and `s ∈ C_A(x)` lies in `U`.
* The quotient `H_x \ Aˣ` has its Borel structure, and the measure `ν` on it is
  compatible with a Haar measure on `Aˣ` and a right-invariant Haar measure on `H_x`.
  This compatibility of the fixed ambient measure is a hypothesis of the theorem, not
  part of the local predicate.

The conclusion is `LocallyBoundedNormalizedCartanOrbitals F x hC ν s`.

## Proof

If the slice contains a regular parameter of the Cartan, it can be used as a Cartan
base point inside the centralizer. Its stabilizer maps isomorphically onto the fixed
ambient stabilizer. Transport the stabilizer Haar measure through that isomorphism
and choose a compatible slice quotient measure. The fixed quotient transfer gives a
single descended test. Absolute convergence on regular Cartan orbits follows from
closedness, as proved in `RegularCartanOrbitFamily`. The ambient discriminant is the
slice discriminant times a complementary factor bounded near the given parameter.
Multiplying by this bound transfers the centralizer's normalized bound. If no point
of the Cartan lying in the slice is regular in `A`, the assertion holds with bound
zero on the neighborhood of `s` where the Cartan stays in the slice. Compactness of
neighborhoods and total disconnectedness enter through the principal averaging step
`exists_lieSlicePrincipalAveraging`, and the unit groups are unimodular by
`unitGroupUnimodularity`.

## Source

The comparison follows the orbital descent and normalization in Robert E. Kottwitz,
*Harmonic analysis on reductive p-adic groups and Lie algebras*, Clay Mathematics
Proceedings 4 (2005), §§17.10–17.11, p. 464. The proof uses semisimple orbital
convergence as in §13.11, p. 452.
