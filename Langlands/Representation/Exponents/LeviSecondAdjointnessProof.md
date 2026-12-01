# Bernstein's second adjointness for represented parabolics: proof

Lean module `Langlands.Representation.Exponents.LeviSecondAdjointnessProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

`leviSecondAdjointness : LeviSecondAdjointnessStatement.{u, v}` proves the unchanged
published proposition
`Langlands.Aubert.General.RepresentedParabolic.LeviSecondAdjointnessStatement` of
[LeviSecondAdjointnessStatement](LeviSecondAdjointnessStatement.md), at its two arbitrary
universes `u` (the field) and `v` (the carriers, which lie in `Type (max u v)`). The
theorem has no hypotheses. Its type is exactly the proposition.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VI.9.6, first Theorem (VI.9.6.1), printed p.201 / PDF p.207, Bernstein's second
adjointness theorem. The source ID is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## What is proved

For every nonarchimedean local field `k : Type u` (with `[Field k] [ValuativeRel k]
[TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]`), every connected reductive
`G` over `Spec k` whose rational points, in the point topology, are locally compact and a
nonarchimedean group, and every pair of actual rational parabolic triples `P = MN`
(`p`, `m`, `n`) and `P̄ = M N̄` (`pbar`, `mbar`, `nbar`) with `mbar ≫ pbar = m ≫ p` and
`pointImage p ⊓ pointImage pbar = pointImage (m ≫ p)`, the theorem gives

```lean
Nonempty (leviInductionFunctor.{u, max u v} p m n hp hn hm hmul ⊣
  leviJacquetFunctor.{u, max u v} pbar mbar nbar hpbar hnbar hmbar hmulbar)
```

that is, normalized induction `i_P^G` is left adjoint to normalized Jacquet restriction
`r_{P̄}^G` on smooth complex representations with carriers in `Type (max u v)`.

The theorem applies to all smooth representations, with no admissibility, finite length or
finite type, and to every pair of represented parabolics `P`, `P̄` as above: the statement
has no standardness hypothesis on `P` (no fixed minimal parabolic is involved), and the
proof adds none. Separately, the imported theorems supply the Iwahori contraction bases and
contracting points that the proof uses, and they prove the unimodularity, the reciprocity of
the Haar moduli of `N(k)` and `N̄(k)`, and the compactness of `P(k) \ G(k)` that it needs.
None of these is a hypothesis of `leviSecondAdjointness`.

## Proof

The proof is one application of `leviSecondAdjointnessFromInputs`
([LeviSecondAdjointnessFromInputsProof](LeviSecondAdjointnessFromInputsProof.md)), which
proves `LeviSecondAdjointnessFromInputsStatement.{u, v}`: seven statements together imply
`LeviSecondAdjointnessStatement.{u, v}`. Each of the seven is supplied by its published
unconditional proof, at the universes the implication requires:

1. `ParabolicDynamicStatement.{u}` (for a connected reductive group `G` over a field, a
   closed subgroup is parabolic exactly when its range is the dynamic parabolic `P(χ)` of a
   cocharacter `χ` defined over the field, Milne, Theorem 25.1):
   `Langlands.GroupScheme.parabolicDynamic`
   ([ParabolicDynamicProof](../../GroupScheme/Absolute/ParabolicDynamicProof.md)).
2. `OppositeDynamicParabolicUniquenessStatement.{u}` (for cocharacters `χ`, `χ'` of a
   connected reductive `G` with the same dynamic centralizer `Z(χ') = Z(χ)` and
   `P(χ)(k) ∩ P(χ')(k) = Z(χ)(k)`, the subgroup functors satisfy `P(χ') = P(χ⁻¹)` and
   `U(χ') = U(χ⁻¹)`, where `χ⁻¹ = Dynamic.oppositeCocharacter χ` inverts the parameter of
   `𝔾_m`; the cocharacter `χ'` itself need not be `χ⁻¹`):
   `Langlands.GroupScheme.oppositeDynamicParabolicUniqueness`
   ([OppositeParabolicUniquenessProof](../../GroupScheme/Dynamic/OppositeParabolicUniquenessProof.md)).
3. `RationalPointFamily.UniformCompressionStabilizationStatement.{u, max u v}` (Renard VI.9.1
   Proposition, uniform stabilization of compact compression):
   `Langlands.Aubert.General.RationalPointFamily.uniformCompressionStabilization.{u, max u v}`
   ([UniformCompressionStabilization](UniformCompressionStabilization.md)), which is proved
   at arbitrary independent universes. The second universe is `max u v` because the
   adjunction is between categories of representations with carriers in `Type (max u v)`.
4. `Dynamic.LeviAdjointDeterminantReciprocityStatement.{u}` (for a maximal split torus `T`
   of a connected reductive group and a cocharacter `ζ` of `T`, the determinant characters
   of the adjoint actions of the centralizer `Z(ζ)` on `Lie U(ζ)` and on `Lie U(-ζ)` add to
   zero):
   `Langlands.GroupScheme.Dynamic.leviAdjointDeterminantReciprocity`
   ([LeviAdjointDeterminantReciprocityProof](../../GroupScheme/Dynamic/LeviAdjointDeterminantReciprocityProof.md)).
5. `RationalPointFamily.RationalReductiveUnimodularityStatement.{u}` (given
   `StandardCocharacterStatement.{u}` as a premise, the modular character of the rational
   points `G(k)` of a connected reductive group over a nonarchimedean local field, in the
   point topology, is identically `1`; Renard V.5.4):
   `Langlands.Aubert.General.RationalPointFamily.rationalReductiveUnimodularity`
   ([RationalReductiveUnimodularityProof](../Aubert/General/RationalReductiveUnimodularityProof.md)).
6. `StandardCocharacterStatement.{u}` (for a maximal split torus, a generic cocharacter and
   any set `J` of simple relative roots, a standard cocharacter for `J` exists, and the
   standard parabolic, Levi and unipotent subgroup functors of `J` are the dynamic subgroups
   of every such cocharacter; this concerns the chosen chamber data and is not a
   standardness assumption on the `P` of the statement):
   `Langlands.GroupScheme.standardCocharacter`
   ([StandardCocharacterProof](../../GroupScheme/Rational/StandardCocharacterProof.md)).
7. `ArbitraryParabolicQuotientCompactStatement.{u}` (compactness of `P(k) \ G(k)` for every
   represented parabolic, Renard V.5.1 Corollary):
   `Langlands.Aubert.General.RepresentedParabolic.arbitraryParabolicQuotientCompact`
   ([ArbitraryParabolicQuotientCompactProof](ArbitraryParabolicQuotientCompactProof.md)).

The Lean term is `leviSecondAdjointnessFromInputs.{u, v}` applied to these seven theorems in
this order, with explicit universe arguments. The module imports the proof modules of the
seven theorems and of the implication. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## Route of the imported proof

The implication `leviSecondAdjointnessFromInputs` is `leviSecondAdjointness_of_structure`
([LeviSecondAdjointnessStructure](LeviSecondAdjointnessStructure.md)). That theorem realizes
`P`, `M` and `N` by a cocharacter `χ`, identifies `N̄(k)` with the rational points of the
opposite unipotent subgroup `N(χ⁻¹)` from the opposition hypothesis
`P(k) ∩ P̄(k) = M(k)`, and applies the general second adjointness theorem
`nonempty_secondAdjunction_of_stableLift` to the point images. Its inputs there are the
natural isomorphism `r_{N̄}(π~) ≅ (r_N π)~` with the stable-lift property, built from the
VI.9.1 stabilization and an element `g` of `G(k)` commuting with `M(k)` with a basis of
opposite Iwahori contractions (`exists_isStableLiftDuality_of_dynamic`), and the duality
`(i_P τ)~ ≅ i_P(τ~)` from compactness of `P(k) \ G(k)` and unimodularity
(`exists_isNaturalIntegralDuality_of_compactSpace`).
This follows Renard's deduction of (VI.9.6.1) from (VI.9.6.2) through the chain (VI.9.6.3)
(printed pp.201–202 / PDF pp.207–208); the Markdown of `LeviSecondAdjointnessStructure`
describes where the Lean argument departs from it.
