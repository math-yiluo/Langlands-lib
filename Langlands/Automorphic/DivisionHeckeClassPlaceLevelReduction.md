# Levels at the places of `Ω` for the Hecke class from levels for prescribed components

Module `Langlands.Automorphic.DivisionHeckeClassPlaceLevelReduction`, namespace
`Langlands.Automorphic.DivisionHeckeClass`.

The module states and proves the conditional reduction

```
DivisionOutsideComponentsPlaceLevelStatement → DivisionHeckeClassPlaceLevelStatement
```

The proposition is `DivisionHeckeClassPlaceLevelReductionStatement`, and its proof is
`divisionHeckeClassPlaceLevelReduction`.

## Shared hypotheses

Both sides of the implication concern the same data:

* a number field `E` and `n = r + 1`;
* a finite-dimensional central `E`-algebra `A` of dimension `n²` (`Algebra.IsCentral E A`,
  `Module.finrank E A = (r + 1) ^ 2`) in which every nonzero element is a unit, so that `A` is a
  central division algebra, whose unit group scheme
  `G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)` is connected reductive (`hG'`);
* a finite set `Ω` of finite places of `E` such that at every `v ∈ Ω` the localized algebra
  `E_v ⊗[E] A` is a division algebra (every nonzero element is a unit) or is isomorphic to
  `M_n(E_v)`. This is the restriction of the Corollary of Deligne–Kazhdan–Vignéras 1984, B.1.e,
  printed p. 81, to factors `GL(n, E_v)` and unit groups of division algebras: a completion
  `M_m(D_v)` with `m > 1` and `D_v` not split is excluded;
* splitting charts `s p hp : E_p ⊗[E] A ≃ M_n(E_p)` (algebra isomorphisms over `E_p`) at the
  finite places `p ∉ Ω`;
* a place `v ∈ Ω`.

The conclusion, `DivisionHeckeClassPlaceLevelStatement`, assumes in addition that the adele
quotient `AdeleQuotient E` is compact, that `S` is a cuspidal realization of `GL_n` trivial on the
positive split centre (`CuspidalPairPoles.IsTrivialOnSplitCentre S`), and that
`sInf : E_∞ ⊗[E] A ≃ M_n(E_∞)` is an archimedean splitting chart. The premise,
`DivisionOutsideComponentsPlaceLevelStatement`, needs none of these: it takes a representation
`σ` directly on `G'(E_∞)`.

## The two statements

* Conclusion: `Langlands.Automorphic.DivisionHeckeClass.DivisionHeckeClassPlaceLevelStatement`
  (module `Langlands.Automorphic.DivisionHeckeClassPlaceLevelStatement`). Under the shared
  hypotheses and the additional ones above, there is one open subgroup `U` of `G'(E_v)` such that
  every irreducible closed invariant subspace of `L²([G'])` in the Hecke class of `S` off `Ω`
  (`IsInHeckeClass hG' S Ω s sInf`) contains a nonzero vector fixed by `U`, inserted at `v`.
* Premise: `DivisionOutsideComponentsPlaceLevelStatement` (module
  `Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement`). Under the shared
  hypotheses, for prescribed characters `χ p hp` of the spherical Hecke algebra at the finite
  places `p ∉ Ω` and a prescribed representation `σ` of `G'(E_∞)` on a complex Hilbert space,
  irreducible on the whole space, there is one open subgroup `U` of `G'(E_v)` that fixes a
  nonzero vector in every irreducible closed invariant subspace `T` of `L²([G'])` with spherical
  Hecke character `χ p hp` (for `divisionL2LocalAction hG' p (s p hp)`) at every `p ∉ Ω` and with
  an isometric `G'(E_∞)`-equivariant copy of `σ` in `T` (after the Corollary of
  Deligne–Kazhdan–Vignéras 1984, B.1.e). The open subgroup `U` is chosen before `T`.

The premise is stated in its module and proved neither there nor here.

The archimedean isotypy of `V_S` is not a premise: the proof uses the theorem
`cuspidalRealizationArchimedeanIsotypic` (module
`Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof`), the proof of
`CuspidalRealizationArchimedeanIsotypicStatement`. This module therefore gives no unconditional
proof of `DivisionHeckeClassPlaceLevelStatement`.

## Notation

As in `Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement`:
`G' = FiniteAlgebraUnits.groupScheme (Module.finBasis E A)`, `hG' : IsConnectedReductive G'`,
`L²([G']) = Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E G')`,
`R' = RestrictionSplitCentre.canonicalL2RightAction E G' centralSplitTorusCharacter hG'`, and
`V_S = cuspidalRealizationClosure E r S ⊆ L²([GL_{r+1}])`. `IsInHeckeClass hG' S Ω s sInf T` is
the conjunction of

* a clause at the finite places: for every `p ∉ Ω` a character `χ` of the spherical Hecke algebra
  with `HasSphericalHeckeCharacterOn (divisionL2LocalAction hG' p (s p hp)) T χ` and
  `HasSphericalHeckeCharacterOn (S.realization.localRepresentation p) ⊤ χ`;
* an archimedean clause: a closed `W ≤ V_S`, irreducible for `canonicalL2InfiniteAction E r`, and
  a linear isometry `f : W → L²([G'])` with values in `T` such that `f y =
  divisionL2InfiniteAction hG' sInf g (f x)` whenever `y = canonicalL2InfiniteAction E r g x`.

The auxiliary results `invariantSubspaceAction`,
`isIrreducibleSubrepresentation_invariantSubspaceAction`,
`isIrreducibleSubrepresentation_comp_iff` and `hasSphericalHeckeCharacterOn_unique` are those of
the module `Langlands.Automorphic.DivisionAlgebraRelativeHeckeClassFinitenessReduction`, and
`divisionL2InfiniteAction_infiniteChart` (the action of `infiniteChart sInf g` under
`divisionL2InfiniteAction hG' sInf` is `R'` of `ofInfinite g`) is in
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`.

## The implemented proof

`divisionHeckeClassPlaceLevelReduction` introduces the premise `hO`, the data of
`DivisionHeckeClassPlaceLevelStatement` and the place `v ∈ Ω`, and applies
`exists_placeLevel_of_outsideComponents`. That theorem argues as follows.

1. *Empty case.* If no subspace of `L²([G'])` is in the Hecke class of `S` off `Ω`, then
   `U = ⊤` (open, `isOpen_univ`) satisfies the conclusion vacuously.
2. *A fixed archimedean component.* Otherwise choose `T₀` in the Hecke class. Its archimedean
   clause gives a closed `W₀ ≤ V_S`, irreducible for `canonicalL2InfiniteAction E r`. `W₀` is
   closed, hence complete (`IsClosed.completeSpace_coe`). The representation of `G'(E_∞)` on `W₀`
   is `σ = (invariantSubspaceAction (canonicalL2InfiniteAction E r)).comp (infiniteChart sInf)`:
   the restriction to `W₀` of the action of `GL_{r+1}(E_∞)`, composed with the archimedean chart.
   It is irreducible on `⊤` by `isIrreducibleSubrepresentation_invariantSubspaceAction` and
   `isIrreducibleSubrepresentation_comp_iff`, since the chart is surjective.
3. *Fixed Hecke characters.* The clause of `T₀` at the finite places gives, for each `p ∉ Ω`, a
   character `χ₀ p hp` (by the `choose` tactic) that is the spherical Hecke character of the
   space of `S` at `p`.
4. *The level.* The premise `hO`, applied to `E, r, A`, the hypotheses on `A` and `Ω`, the charts
   `s`, the characters `χ₀`, the Hilbert space `W₀` with `σ`, and `v`, gives an open subgroup `U`
   of `G'(E_v)`.
5. *Every member has the prescribed components.* Let `T` be irreducible and in the Hecke class.
   - At `p ∉ Ω`, the class gives a character `χ` that is the spherical Hecke character of both
     `T` and the space of `S`. By `hasSphericalHeckeCharacterOn_unique` on the space of `S`,
     `χ = χ₀ p hp`, so `T` has the Hecke character `χ₀ p hp`.
   - At the archimedean place, the class gives `W ≤ V_S`, irreducible for
     `canonicalL2InfiniteAction E r`, and an isometry `f : W → L²([G'])` with values in `T`.
     `cuspidalRealizationArchimedeanIsotypic` (with `CompactSpace (AdeleQuotient E)` and the
     triviality of `S` on the positive split centre) gives a linear isometric equivalence
     `u : W₀ ≃ W` intertwining the actions of `GL_{r+1}(E_∞)`. The isometry `f ∘ u : W₀ → L²([G'])`
     has values in `T`. For `g ∈ G'(E_∞)` and `x ∈ W₀`, the intertwining property of `u` at
     `infiniteChart sInf g`, then that of `f`, give
     `f (u (σ g x)) = divisionL2InfiniteAction hG' sInf (infiniteChart sInf g) (f (u x))`, and
     `divisionL2InfiniteAction_infiniteChart` rewrites the right side as `R' (ofInfinite g)`
     applied to `f (u x)`.

   So the conclusion of the premise applies to `T` and gives a nonzero vector of `T` fixed by
   `R' (ofPlace E G' (.inr v) b)` for all `b ∈ U`.

## Implementation notes

The module declares the local instances of
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessStatement` for the general linear group
scheme (`IsAffine`, `LocallyOfFiniteType`) and the `AddCommGroup` structures on the spaces of
automorphic functions and on `S.Space` (each `Submodule.addCommGroup _`), so that the Hecke
characters of the space of `S` elaborate with the same instances as in `IsInHeckeClass`. As in
`Langlands.Automorphic.DivisionAlgebraHeckeClassFinitenessReduction`, the unit group scheme
`FiniteAlgebraUnits.groupScheme` is made locally irreducible (`attribute [local irreducible]`,
with `set_option allowUnsafeReducibility true`), and the instances it needs are restored as the
local instances `divisionPlaceLevelReductionUnitsIsAffine` and
`divisionPlaceLevelReductionUnitsSmooth`. The proof uses `choose` to obtain `χ₀` and applies
`subst` to `χ = χ₀ p hp` to transport the Hecke character hypothesis.

## Provenance

The reduction is internal to the Library. It translates the Hecke class of a cuspidal
representation of `GL_n` into prescribed components on `G'`: the spherical Hecke characters of
`S` at the finite places outside `Ω`, and one irreducible constituent of `V_S` under
`GL_n(E_∞)`, transported to `G'(E_∞)` by the archimedean chart. These are the data that the
premise prescribes. The module uses no literature assertion beyond the premise and the Library
results named above.

## Sources

* P. Deligne, D. Kazhdan, M.-F. Vignéras, *Représentations des algèbres centrales simples
  p-adiques*, in Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur
  un corps local*, Hermann, 1984. Retained source `bdkv-1984-representations-local-field`,
  SHA-256 `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3` (printed page =
  PDF page − 4). B.1.e, Corollary, printed p. 81.
