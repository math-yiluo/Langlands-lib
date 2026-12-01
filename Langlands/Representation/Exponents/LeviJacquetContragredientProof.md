# Jacquet modules of contragredients for represented parabolics: proof

Lean module `Langlands.Representation.Exponents.LeviJacquetContragredientProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

`leviJacquetContragredient : LeviJacquetContragredientStatement.{u, v}` proves the unchanged
published proposition
`Langlands.Aubert.General.RepresentedParabolic.LeviJacquetContragredientStatement` of
[LeviJacquetContragredientStatement](LeviJacquetContragredientStatement.md), at its two
arbitrary universes `u` (the field) and `v` (the carriers). The theorem has no hypotheses.
Its type is exactly the proposition.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, VI.9.6, second Theorem (VI.9.6.2), printed p.201 / PDF p.207:
`r_{P̄}^G π̃ ≅ (r_P^G π)~`, naturally in the smooth representation `π`. The source ID is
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
Nonempty (SmoothRep.contragredientFunctor.{0, u, v} ⋙
    leviJacquetFunctor.{u, v} pbar mbar nbar hpbar hnbar hmbar hmulbar ≅
  (leviJacquetFunctor.{u, v} p m n hp hn hm hmul).op ⋙
    SmoothRep.contragredientFunctor.{0, u, v})
```

a natural isomorphism `r_{P̄}^G(π̃) ≅ (r_P^G π)~` of functors from the opposite of the
category of smooth complex representations of `G(k)` with carriers in `Type v` to smooth
representations of `M(k)`. It holds for every smooth `π`, with no admissibility, finite
length or finite type.

It also holds for every pair of represented parabolics `P`, `P̄` as above: the statement has
no standardness hypothesis on `P` (no fixed minimal parabolic is involved), and the proof
adds none. Separately, the imported theorems supply the Iwahori contraction bases and
contracting points that the proof uses, and they prove the reciprocity of the Haar moduli of
`N(k)` and `N̄(k)` that it needs. None of these is a hypothesis of
`leviJacquetContragredient`.

## Proof

The proof is one application of `leviJacquetContragredientFromInputs`
([LeviJacquetContragredientFromInputsProof](LeviJacquetContragredientFromInputsProof.md)),
which proves `LeviJacquetContragredientFromInputsStatement.{u, v}`: four statements together
imply `LeviJacquetContragredientStatement.{u, v}`. Each of the four is supplied by its
published unconditional proof, at the universes the implication requires:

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
3. `RationalPointFamily.UniformCompressionStabilizationStatement.{u, v}` (Renard VI.9.1
   Proposition, uniform stabilization of compact compression):
   `Langlands.Aubert.General.RationalPointFamily.uniformCompressionStabilization.{u, v}`
   ([UniformCompressionStabilization](UniformCompressionStabilization.md)), proved at
   arbitrary independent universes; here the carrier universe is `v` itself.
4. `Dynamic.LeviAdjointDeterminantReciprocityStatement.{u}` (for a maximal split torus `T`
   of a connected reductive group and a cocharacter `ζ` of `T`, the determinant characters
   of the adjoint actions of the centralizer `Z(ζ)` on `Lie U(ζ)` and on `Lie U(-ζ)` add to
   zero):
   `Langlands.GroupScheme.Dynamic.leviAdjointDeterminantReciprocity`
   ([LeviAdjointDeterminantReciprocityProof](../../GroupScheme/Dynamic/LeviAdjointDeterminantReciprocityProof.md)).

The Lean term is `leviJacquetContragredientFromInputs.{u, v}` applied to these four theorems
in this order, with explicit universe arguments. The module imports the proof modules of the
four theorems and of the implication. The only axioms used are `propext`,
`Classical.choice` and `Quot.sound`.

## Route of the imported proof

The implication `leviJacquetContragredientFromInputs` is
`leviJacquetContragredient_of_structure`
([LeviJacquetContragredientStructure](LeviJacquetContragredientStructure.md)). That theorem
realizes `P`, `M` and `N` by a cocharacter `χ` through the parabolic dynamic statement,
identifies `N̄(k)` with the rational points of the opposite unipotent subgroup `N(χ⁻¹)` by
uniqueness of the opposite dynamic parabolic and the hypothesis `P(k) ∩ P̄(k) = M(k)`, and
reduces to the dynamic case, where the isomorphism is built from the VI.9.1 stabilization,
an element `g` of `G(k)` commuting with `M(k)` with a basis of opposite Iwahori
contractions, and the reciprocity of the Haar moduli of
conjugation on `N(k)` and `N̄(k)` obtained from the adjoint determinant reciprocity. This
corresponds to Renard's construction of an `M`-equivariant nondegenerate pairing
`r_P^G(V) × r_{P̄}^G(Ṽ) → ℂ` normalized by (VI.9.6.4) (printed pp.202–205 /
PDF pp.208–211); the Markdown of `LeviJacquetContragredientStructure` and the modules it
cites describe the Lean argument in detail.
