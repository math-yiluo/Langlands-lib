# Complete reducibility by finite orbit spans

`Langlands.Compact.SmoothMaschke.smoothMaschke` proves
`Langlands.Compact.SmoothMaschke.SmoothMaschkeStatement` for a compact
topological group `P` and field `k`. The argument extends David Renard,
*Représentations des groupes réductifs p-adiques*, French version dated
9 July 2026, IV.1.1, Theorem (i)–(iii), printed p. 88 (PDF p. 94,
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`).
The extension uses the finite quotient order hypothesis precisely when
applying finite Maschke.

## Finiteness

`isFiniteVector ρ hs x` applies `Compact.CharZero.finite_orbit_of_smooth`
to the whole group. Despite the namespace, this finite-orbit lemma works
over every field. The stabilizer contains an open subgroup, hence is open
and has finite index by compactness. The orbit is therefore finite and
its span finite-dimensional. For `finiteDimensional_of_irreducible`, choose
a nonzero vector and use `span_range_orbit_eq_top`.

`isOpen_ker` chooses an open subgroup fixing each vector of a finite basis.
Their intersection is open and acts identically on the basis, hence on the
whole space, so the kernel is open. This step even works without compactness.
`exists_finiteQuotient` uses the kernel of `ρ.asGroupHom` as the open normal
subgroup. Its quotient is discrete and finite by compactness, and the
projection is continuous. `QuotientGroup.lift` supplies the representation
on the quotient and gives back the original action on composition.

## The group-algebra action

For `h : InvertibleProOrder k P`, `h.isUnit_card_quotient` makes the order
of this quotient nonzero in `k`. Mathlib's finite Maschke theorem gives
semisimplicity for the quotient action. The projection is surjective, so
the two actions have identical sets of operators. The order isomorphism
of `Category.SubrepresentationRange` identifies their subrepresentation
lattices and transports the complement property. This proves
`isSemisimpleRepresentation_of_finiteDimensional`.

`isSemisimpleModule h ρ hs` applies this result to each
`FiniteVectors.orbitSubrepresentation ρ x`. Each inherits smoothness by
restricting the open fixers. Its inclusion is an intertwiner and gives a
`k[P]`-linear map into `ρ.asModule`. The range is semisimple and contains
`x`. These ranges generate the whole module, so
`isSemisimpleModule_of_isSemisimpleModule_submodule'` applies. Different
orbit spans may use different finite quotients.

## Splitting and use

`exists_retraction` extends the identity along an injective intertwiner into
`ρ` by the module extension property. Taking the inclusion of an invariant
subspace gives `exists_subrepresentation_retraction`. `exists_section`
lifts the identity through a surjection out of `ρ` by the module lifting
property. In both cases `IntertwiningMap.equivLinearMapAsModule` transports
the solution back to an equivariant linear map. The opposite endpoint of
an injection or surjection needs no separate smoothness hypothesis.

For a bundled smooth representation `N`, the term
`isSemisimpleModule h N.representation N.isSmooth` gives the same module
instance. With `Langlands.Representation.Compact.FieldIsotypic` imported,
installing this instance locally gives `projector τ N.representation` for
any simple `τ`, the internal direct sum `isInternal_block N.representation`
with classical decidable equality, and `intertwiner_ext` for testing equality
on simple subrepresentations.
