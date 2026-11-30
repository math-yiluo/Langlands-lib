# The distinguished vertices α₂ and α₄ of E₆ over totally complex number fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE6DistinguishedVerticesProof`.

`numberFieldTotallyComplexTypeE6DistinguishedVertices` proves
`NumberFieldTotallyComplexTypeE6DistinguishedVerticesStatement` (module
[`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md))
in every universe `u`:

```lean
theorem numberFieldTotallyComplexTypeE6DistinguishedVertices :
    NumberFieldTotallyComplexTypeE6DistinguishedVerticesStatement.{u}
```

Let `K` be a totally complex number field and `G` an affine, locally finite-type, simply
connected, absolutely almost-simple group over `K`. Let `d` be actual Tits index data of `G`
and `e` a numbering of its simple vertices with Cartan matrix `CartanMatrix.E 6`. Then the
vertices `e.symm 1` and `e.symm 3` are distinguished. In Bourbaki's numbering these are `α₂`
and `α₄`. The statement covers both the inner and the outer forms.

## Proof

The theorem applies the three results below and adds no further argument.

1. `numberFieldTotallyComplexTypeE6Isotropy` (module
   [`Rational.NumberFieldTotallyComplexTypeE6IsotropyProof`](NumberFieldTotallyComplexTypeE6IsotropyProof.md))
   proves `NumberFieldTotallyComplexTypeE6IsotropyStatement`: every such group has positive
   split rank.
2. `numberFieldTotallyComplexTypeE6BranchDistinguished_of_isotropy` (module
   [`Rational.NumberFieldTypeE6BranchOfIsotropy`](NumberFieldTypeE6BranchOfIsotropy.md))
   turns this isotropy into `NumberFieldTotallyComplexTypeE6BranchDistinguishedStatement`.
   The short-arm vertex `1` (`α₂`) is distinguished. If it were not, the distinguished vertices
   would be exactly the two long-arm endpoints. The anisotropic kernel would then be a simply
   connected D₄ group with zero vector Tits obstruction, which is isotropic over a totally
   complex field. This contradicts its anisotropy.
3. `numberFieldTotallyComplexOuterTypeAMiddleObstruction` (module
   [`Rational.NumberFieldTotallyComplexOuterTypeAMiddleObstructionProof`](NumberFieldTotallyComplexOuterTypeAMiddleObstructionProof.md))
   proves `NumberFieldTotallyComplexOuterTypeAMiddleObstructionStatement`. Over a totally
   complex number field, an anisotropic simply connected absolutely almost-simple group of
   outer type `A_{2m+1}` has nonzero Tits obstruction at the middle fundamental weight.

`numberFieldTypeE6DistinguishedVerticesReduction` (module
[`Rational.NumberFieldTypeE6NodeReduction`](NumberFieldTypeE6NodeReduction.md)) takes the
propositions of steps 2 and 3 and gives the target. Given that `α₂` is distinguished, suppose
`α₄` is not. Then the distinguished vertices are `{α₂}` or, for an outer form, `{α₁, α₂, α₆}`.
The inner index with distinguished vertices `{α₂}` cannot occur over any field
(`TitsIndexData.not_hasRankOneE6BranchIndex`). In the two outer cases the anisotropic kernel
is an anisotropic outer form of type `A₅` (distinguished vertices `{α₂}`) or `A₃`
(distinguished vertices `{α₁, α₂, α₆}`). The integral fundamental weight at the central
vertex `α₄` lies in the root lattice, so its Tits obstruction is zero. It restricts to the
middle fundamental weight of the kernel, where the kernel has the same obstruction. This
contradicts step 3 with `m = 2` or `m = 1`.

## Source

Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory`, §6.8. For inner forms see printed
pp. 382–383: these groups are isotropic, and of the indices (6.57) only those with `α₂` and
`α₄` distinguished remain. For outer forms see printed p. 385: "α₂ and α₄ must be
distinguished vertices". The book proves the outer case with Theorem 6.20 and the vanishing
of the cohomology of simply connected groups of type `²E₆` over totally imaginary fields.
This proof instead excludes the outer indices with the middle Tits obstruction of the outer
type `A` anisotropic kernel, as described above. The route is derived from the cited results
(provenance: derived).
