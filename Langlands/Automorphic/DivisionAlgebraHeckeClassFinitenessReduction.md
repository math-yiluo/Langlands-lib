# Finiteness of the Hecke class on a division algebra from four premises

Module `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

The module states and proves the conditional reduction

```
DivisionAlgebraUnitsCompactQuotientStatement →
  DivisionHeckeClassCommonLevelStatement →
  RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement →
  CuspidalRealizationArchimedeanIsotypicStatement →
  DivisionAlgebraHeckeClassFinitenessStatement
```

The proposition is `DivisionAlgebraHeckeClassFinitenessReductionStatement`, and its proof is
`divisionAlgebraHeckeClassFinitenessReduction`. The conclusion is exactly
`Langlands.Automorphic.DivisionHeckeClass.DivisionAlgebraHeckeClassFinitenessStatement` (module
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`): the finiteness of the
members of a Hilbert sum decomposition of `L²([G'])`, for the units `G'` of a central division
algebra, that are in the Hecke class of a cuspidal representation of `GL_n` (Deligne–Kazhdan–
Vignéras 1984, B.1.e, Corollary). The four premises are stated in their modules and proved
neither there nor here:

* `Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement` (module
  `Langlands.Global.DivisionAlgebraUnitsCompactQuotientStatement`): the canonical quotient
  `[G']` of the units of a central division algebra over a number field is compact (its
  conjunct `.2.1`), among other compactness assertions;
* `DivisionHeckeClassCommonLevelStatement` (module
  `Langlands.Automorphic.DivisionHeckeClassCommonLevelStatement`): one open subgroup `L` of
  `G'(𝔸_{E,f})` such that every irreducible closed invariant subspace of `L²([G'])` in the Hecke
  class contains a nonzero `L`-fixed vector (adapted from DKV B.1.d–e);
* `Langlands.Global.RestrictionSplitCentre.CompactQuotientFixedLevelFinitenessStatement` (module
  `Langlands.Global.CompactQuotientFixedLevelFinitenessStatement`): on a compact canonical
  quotient `[G]`, only finitely many members of an orthogonal family of irreducible closed
  invariant subspaces of `L²([G])` contain a nonzero `L`-fixed vector and an isometric
  `G(F_∞)`-equivariant copy of a fixed irreducible `σ` (an analogue of DKV Appendix 2);
* `CuspidalRealizationArchimedeanIsotypicStatement` (module
  `Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicStatement`): any two irreducible
  closed `GL_n(E_∞)`-invariant subspaces of `V_S = cuspidalRealizationClosure E r S` are
  unitarily equivalent.

This module therefore gives no unconditional proof of the finiteness of the Hecke class.

## Auxiliary results

*Transported action* (section `Transport`). For a group isomorphism
`χ : M ≃* GL_{r+1}(E_∞)` and a subspace `W` of `L²([GL_{r+1}])` invariant under
`canonicalL2InfiniteAction E r`, `transportedInfiniteAction χ hW` is the representation of `M`
on `W` given by `g ↦` the restriction to `W` of `canonicalL2InfiniteAction E r (χ g)`. The lemma
`transportedInfiniteAction_coe` computes it in `L²([GL_{r+1}])`, by `rfl`.
`isIrreducibleSubrepresentation_transportedInfiniteAction`: if `W` is an irreducible
subrepresentation of `canonicalL2InfiniteAction E r`, then the whole space `W` (`⊤`) is an
irreducible subrepresentation of the transported action. A closed invariant `V ≤ W` maps under
the inclusion `W.subtype` to a closed subspace of `L²([GL_{r+1}])` (closed embedding of the closed
subspace `W`), invariant because `χ` is surjective; by irreducibility of `W` its image is `⊥` or
`W`, and injectivity of `W.subtype` gives `V = ⊥` or `V = ⊤`.

*The archimedean chart* (section `HeckeClass`). `divisionL2InfiniteAction_infiniteChart`: for
`g ∈ G'(E_∞)`, `divisionL2InfiniteAction hG' sInf (infiniteChart sInf g)` is the right
translation `R' (ofInfinite E G' g)`, by unfolding `divisionL2InfiniteAction` and
`MulEquiv.symm_apply_apply`.

*One intertwiner for every member.* `exists_intertwining_of_isInHeckeClass`: let `T` be in the
Hecke class of `S` off `Ω` (`IsInHeckeClass hG' S Ω s sInf T`) and let `W₀ ≤ V_S` be an
irreducible subrepresentation of `canonicalL2InfiniteAction E r`. Assuming
`CuspidalRealizationArchimedeanIsotypicStatement`, there is a linear isometry
`W₀ →ₗᵢ[ℂ] L²([G'])` with values in `T` intertwining `transportedInfiniteAction (infiniteChart sInf)`
with `g ↦ R' (ofInfinite E G' g)`. The archimedean clause of `IsInHeckeClass` gives an
irreducible `W ≤ V_S` and an isometry `f : W → L²([G'])` with values in `T` intertwining
`canonicalL2InfiniteAction E r` with `divisionL2InfiniteAction hG' sInf`. The isotypy premise gives
an equivariant isometric equivalence `u : W₀ ≃ W`, and the isometry is `f ∘ u`; its intertwining
property follows from those of `u` and `f` at `infiniteChart sInf g` and from
`divisionL2InfiniteAction_infiniteChart`.

*The finiteness for fixed data.* `finite_setOf_isInHeckeClass_of_premises` proves the conclusion
of the target for fixed `E, r, S, A, Ω, s, sInf, P`; see below.

## The implemented proof

`divisionAlgebraHeckeClassFinitenessReduction` introduces the four premises and the data of
`DivisionAlgebraHeckeClassFinitenessStatement` and applies `finite_setOf_isInHeckeClass_of_premises`.
That lemma argues as follows, for `G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` and
`R'` the right regular representation of `G'(𝔸_E)` on `L²([G'])`.

1. *Empty case.* If no `P i` is in the Hecke class, the set is empty, hence finite.
2. *A fixed archimedean type.* Otherwise choose `i₀` with `P i₀` in the Hecke class. Its
   archimedean clause gives an irreducible subrepresentation `W₀ ≤ V_S` of
   `canonicalL2InfiniteAction E r`. `W₀` is closed, hence complete, and
   `σ = transportedInfiniteAction (infiniteChart sInf)` is a representation of `G'(E_∞)` on the
   Hilbert space `W₀`, irreducible on `⊤` by
   `isIrreducibleSubrepresentation_transportedInfiniteAction`.
3. *Compactness.* `A` is nontrivial because `finrank E A = (r + 1)² > 0`
   (`Module.nontrivial_of_finrank_pos`), so the compactness premise applies to `E`, `A` (with
   `Algebra.IsCentral E A`) and gives `CompactSpace (CanonicalQuotient E G')`.
4. *A common level.* The level premise, applied to the same data, gives an open subgroup `L` of
   `G'(𝔸_{E,f})` such that every `P i` in the Hecke class has a nonzero `L`-fixed vector.
5. *Finiteness.* The fixed-level premise, applied to `G'`, `hG'`, the compactness of step 3, `L`,
   the Hilbert space `W₀` with `σ`, and the family `P` (orthogonal by `IsHilbertSum.OrthogonalFamily`),
   gives the finiteness of the set of `i` such that `P i` has a nonzero `L`-fixed vector and an
   isometric `σ`-equivariant copy of `W₀`. Every `i` in the Hecke class is in that set, by step 4
   and `exists_intertwining_of_isInHeckeClass`, so the Hecke class is finite (`Set.Finite.subset`).

## Implementation notes

The unit group scheme `FiniteAlgebraUnits.groupScheme` is reducible, and unification of two
of its instances with different proof terms unfolds its whole categorical construction. The
section `HeckeClass` makes it locally irreducible (`attribute [local irreducible]`, with
`set_option allowUnsafeReducibility true`), as `Langlands/TraceFormula/WeilSummandLocalFactor.lean`
does, and restores the instances it needs as the local instances `divisionReductionUnitsIsAffine`
and `divisionReductionUnitsSmooth`, from `FiniteAlgebraUnits.groupScheme_isAffine` and
`FiniteAlgebraUnits.groupScheme_smooth`. The local instances `divisionReductionGeneralLinearIsAffine`
and `divisionReductionGeneralLinearLocallyOfFiniteType` supply the instances for `GL_{r+1}`, as in
the modules imported. The proofs use term-mode projections and `Exists.elim` in place of
destructuring tactics on the hypotheses about `G'`, which keeps elaboration fast.

## Provenance

The decomposition follows the proof of the Corollary of DKV B.1.e, as written in the Markdown of
`DivisionAlgebraHeckeClassFinitenessStatement`: the compactness of `[G']` (step 1 there), the
bound on the level of the members (steps 2–7) and the fixed-level count (step 8). The fixed-level
count is used for one fixed representation `σ` of `G'(E_∞)`; the isotypy of `V_S` under
`GL_n(E_∞)`, which the archimedean comparison in step 2 there uses, is the premise that makes the
archimedean subspace provided by each member replaceable with one fixed `W₀`. Each premise's
Markdown gives its mathematical argument and sources. The module uses no literature assertion
beyond the four premises and the published Library definitions named above.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.d–e, printed pp. 79–81, and Appendix 2, printed pp. 108–109.
