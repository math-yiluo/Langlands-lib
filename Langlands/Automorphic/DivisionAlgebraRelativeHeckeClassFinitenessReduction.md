# Finiteness of the relative Hecke class on a division algebra from three premises

Module `Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

The module states and proves the conditional reduction

```
DivisionOutsideComponentsCommonLevelStatement →
  RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement →
  RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement →
  DivisionAlgebraRelativeHeckeClassFinitenessStatement
```

The proposition is `DivisionAlgebraRelativeHeckeClassFinitenessReductionStatement`, and its proof
is `divisionAlgebraRelativeHeckeClassFinitenessReduction`. The conclusion is exactly
`Langlands.Automorphic.DivisionHeckeClass.DivisionAlgebraRelativeHeckeClassFinitenessStatement`
(module `Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessStatement`). It asserts
the finiteness of the members of a Hilbert sum decomposition of `L²([G'])`, for the units `G'` of
a central division algebra, that are in the Hecke class of an irreducible summand `T₀` of
`L²([G'])` off `Ω` (`IsInDivisionHeckeClass`). The three premises are stated in their modules and
proved neither there nor here:

* `DivisionOutsideComponentsCommonLevelStatement` (module
  `Langlands.Automorphic.DivisionOutsideComponentsCommonLevelStatement`): one open subgroup `L` of
  `G'(𝔸_{E,f})` fixes a nonzero vector in every irreducible closed invariant subspace of
  `L²([G'])` with prescribed spherical Hecke characters at the finite places outside `Ω` and an
  isometric `G'(E_∞)`-equivariant copy of a prescribed irreducible `σ` (DKV B.1.e, Corollary);
* `Langlands.Global.RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement` (module
  `Langlands.Global.CompactQuotientFixedLevelFinitenessStatement`): on a compact canonical
  quotient `[G]`, only finitely many members of an orthogonal family of irreducible closed
  invariant subspaces of `L²([G])` contain a nonzero `L`-fixed vector and an isometric
  `G(F_∞)`-equivariant copy of a fixed irreducible `σ` (an analogue of DKV Appendix 2);
* `Langlands.Global.RestrictionSplitCentre.CompactQuotientArchimedeanIsotypicStatement` (module
  `Langlands.Global.CompactQuotientArchimedeanIsotypicStatement`): for compact `[G]`, any two
  irreducible closed `G(F_∞)`-invariant subspaces of an irreducible closed invariant subspace of
  `L²([G])` are unitarily equivalent.

The compactness of `[G']` is not a premise: the proof uses the theorem
`Langlands.Global.divisionAlgebraUnitsCompactQuotient` (module
`Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof`), its conjunct `.2.1`. The hypothesis
`¬ FiniteDimensional ℂ T₀` of the target is not used. This module therefore gives no
unconditional proof of the finiteness of the relative Hecke class.

## Auxiliary results

*Restriction to an invariant subspace* (section `InvariantSubspace`). For a representation `ρ`
of a group `M` on a complex inner product space `V` and a `ρ`-invariant subspace `W`,
`invariantSubspaceAction ρ hW` is the representation of `M` on `W` by the restrictions of the
`ρ g`. The lemma `invariantSubspaceAction_coe` computes it in `V`, by `rfl`.
`isIrreducibleSubrepresentation_invariantSubspaceAction`: if `W` is an irreducible
subrepresentation of `ρ`, the whole space `W` (`⊤`) is an irreducible subrepresentation of the
restricted action. A closed invariant `U ≤ W` maps under the inclusion `W.subtype` to a closed
invariant subspace of `V` (closed embedding of the closed subspace `W`). Its image is `⊥` or `W`
by irreducibility, and injectivity of `W.subtype` gives `U = ⊥` or `U = ⊤`. The proof is that of
`isIrreducibleSubrepresentation_transportedInfiniteAction` in
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`, for a general `ρ`.

*Composition with a surjection.* `isIrreducibleSubrepresentation_comp_iff`: for a surjective
group homomorphism `φ : N →* M`, `W` is an irreducible subrepresentation of `ρ.comp φ` exactly
when it is one of `ρ`, because both have the same invariant subspaces.

*Uniqueness of the Hecke character.* `hasSphericalHeckeCharacterOn_unique`: if
`HasSphericalHeckeCharacterOn σ W χ` and `HasSphericalHeckeCharacterOn σ W χ'`, then `χ = χ'`.
The first hypothesis provides a nonzero fixed vector `x` in `W`, on which every Hecke operator
`h` acts by `χ h` and by `χ' h`. Then `χ h • x = χ' h • x` gives `χ h = χ' h`
(`smul_left_injective`).

*The archimedean action* (section `HeckeClass`).
`isIrreducibleSubrepresentation_divisionL2InfiniteAction_iff`: a subspace of `L²([G'])` is an
irreducible subrepresentation of `divisionL2InfiniteAction hG' sInf` exactly when it is one of
the right translations `R'.comp (ofInfinite E G').toMonoidHom` by `G'(E_∞)`. The two actions have
the same invariant subspaces: by `divisionL2InfiniteAction_infiniteChart` (module
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`), the action of
`infiniteChart sInf g` is the right translation by `g`, and `infiniteChart sInf` is bijective.

*One intertwiner for every member.* `exists_intertwining_of_isInDivisionHeckeClass`: let `T` be
in the Hecke class of `T₀` off `Ω`, and let `W₀ ≤ T₀` be an irreducible subrepresentation of the
right translations by `G'(E_∞)`. Assuming `CompactQuotientArchimedeanIsotypicStatement` and the
compactness of `[G']`, there is a linear isometry `W₀ →ₗᵢ[ℂ] L²([G'])` with values in `T`
intertwining `invariantSubspaceAction` with the right translations by `G'(E_∞)`. The archimedean
clause of `IsInDivisionHeckeClass` gives an irreducible `W ≤ T₀`, for
`divisionL2InfiniteAction hG' sInf` and hence for `G'(E_∞)`, and an isometry `f : W → L²([G'])`
with values in `T`. The isotypy premise gives an equivariant isometric equivalence `u : W₀ ≃ W`,
and the isometry is `f ∘ u`. Its intertwining property follows from those of `u` and of `f` at
`infiniteChart sInf g`, with `divisionL2InfiniteAction_infiniteChart`.

## The implemented proof

`divisionAlgebraRelativeHeckeClassFinitenessReduction` introduces the three premises and the data
of `DivisionAlgebraRelativeHeckeClassFinitenessStatement` and applies
`finite_setOf_isInDivisionHeckeClass_of_premises`. That lemma argues as follows, for
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` and `R'` the right regular
representation of `G'(𝔸_E)` on `L²([G'])`.

1. *Empty case.* If no `P i` is in the Hecke class of `T₀`, the set is empty, hence finite.
2. *A fixed archimedean type.* Otherwise choose `i₀` with `P i₀` in the class. Its archimedean
   clause gives a closed `W₀ ≤ T₀`, irreducible for `divisionL2InfiniteAction hG' sInf`, hence for
   the right translations by `G'(E_∞)`. `W₀` is closed, hence complete, and
   `σ = invariantSubspaceAction` is a representation of `G'(E_∞)` on the Hilbert space `W₀`,
   irreducible on `⊤`.
3. *Fixed Hecke characters.* Its clause at the finite places gives, for each `p ∉ Ω`, a character
   `χ₀ p hp` (chosen with `Exists.choose`) that is the spherical Hecke character of `T₀`.
4. *Compactness.* `A` is nontrivial because `finrank E A = (r + 1)² > 0`
   (`Module.nontrivial_of_finrank_pos`). So `divisionAlgebraUnitsCompactQuotient` applies to
   `E`, `A` (with `Algebra.IsCentral E A`) and gives `CompactSpace (CanonicalQuotient E G')`.
5. *A common level.* The level premise, applied to the data, the characters `χ₀` and the
   representation `σ` on `W₀`, gives an open subgroup `L` of `G'(𝔸_{E,f})`.
6. *Finiteness.* The fixed-level premise, applied to `G'`, `hG'`, the compactness of step 4, `L`,
   `σ` on `W₀` and the family `P` (orthogonal by `IsHilbertSum.OrthogonalFamily`), gives the
   finiteness of the set of `i` such that `P i` has a nonzero `L`-fixed vector and an isometric
   `σ`-equivariant copy of `W₀`. Let `P i` be in the Hecke class of `T₀`.
   `exists_intertwining_of_isInDivisionHeckeClass` gives the copy of `W₀`. At each `p ∉ Ω`, the
   class gives a character `χ` that is the Hecke character of both `P i` and `T₀`. Hence `χ = χ₀ p hp`
   by `hasSphericalHeckeCharacterOn_unique`. So the level premise applies to `P i` and gives the
   `L`-fixed vector. Every `i` in the Hecke class is in the finite set, so the Hecke class is
   finite (`Set.Finite.subset`).

## Implementation notes

As in `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`, the section
`HeckeClass` makes the unit group scheme `FiniteAlgebraUnits.groupScheme` locally irreducible
(`attribute [local irreducible]`, with `set_option allowUnsafeReducibility true`). It restores the
instances it needs as the local instances `divisionRelativeUnitsIsAffine` and
`divisionRelativeUnitsSmooth`, from `FiniteAlgebraUnits.groupScheme_isAffine` and
`FiniteAlgebraUnits.groupScheme_smooth`. The proofs use term-mode projections and `Exists.elim` in
place of destructuring tactics on the hypotheses about `G'`. The equivalence of the two archimedean
actions is proved pointwise from `divisionL2InfiniteAction_infiniteChart`, because a definitional
equation between the two representations is slow to check. The elaboration of
`finite_setOf_isInDivisionHeckeClass_of_premises` needs `maxHeartbeats 400000`.

## Provenance

The decomposition follows the argument written in the Markdown of
`DivisionAlgebraRelativeHeckeClassFinitenessStatement`: the compactness of `[G']` (step 1 there),
the common level of the members (steps 2–6, here the level premise) and the fixed-level count
(step 6, here the fixed-level premise). The fixed-level count is used for one fixed
representation `σ` of `G'(E_∞)`. The isotypy premise makes the archimedean subspace provided by
each member replaceable with one fixed `W₀ ≤ T₀`. Each premise's Markdown gives its mathematical
argument and sources. The module uses no literature assertion beyond the three premises and the
published Library results named above.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.d–e, printed pp. 79–81, and Appendix 2, printed pp. 108–109.
