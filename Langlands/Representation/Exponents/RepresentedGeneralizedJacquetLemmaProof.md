# Renard VI.9.1 for an Iwahori decomposition along an arbitrary parabolic: proof

Module `Langlands.Representation.Exponents.RepresentedGeneralizedJacquetLemmaProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

This module proves the proposition
`Langlands.Aubert.General.RepresentedParabolic.RepresentedGeneralizedJacquetLemmaStatement.{u, v}`
(module `Langlands.Representation.Exponents.RepresentedIwahoriDecompositionStatements`) as

```text
Langlands.Aubert.General.RepresentedParabolic.representedGeneralizedJacquetLemma :
  RepresentedGeneralizedJacquetLemmaStatement.{u, v}
```

for arbitrary independent universe levels `u` (field) and `v` (representation carrier).
The statement is the Theorem of Renard 2026, VI.9.1 (generalized Jacquet lemma), with
the source's hypothesis on `K`: an Iwahori decomposition in the sense of V.5.2 (ii). Its
Markdown, `RepresentedIwahoriDecompositionStatements.md`, explains the formulation and
its relation to the source.

## What is proved

Let `k` be a nonarchimedean local field in `Type u` and `G` a connected reductive group
scheme over `k`, with `G(k)` carrying `RationalPointFamily.pointTopology` and the stated
`LocallyCompactSpace` and `NonarchimedeanGroup` instances. Let `P = MN` (maps `p`, `m`,
`n`) and `P̄ = M N̄` (maps `pbar`, `mbar`, `nbar`) be actual rational parabolics with
rational Levi subgroups, geometric unipotent radicals and isomorphic multiplication maps,
with the same Levi (`mbar ≫ pbar = m ≫ p`) and with
`pointImage p ⊓ pointImage pbar = pointImage (m ≫ p)`. Let `K` be a compact open
subgroup of `G(k)` with `K = (K ∩ N̄(F)) (K ∩ M(F)) (K ∩ N(F))`, in this order. Then for
every `V : Type v` with `[AddCommGroup V] [Module ℂ V]` and every smooth complex
representation `ρ` of `G(k)` on `V`, the map

`Jacquet.fixedJacquetMap ρ (pointImage (n ≫ p)) (pointImage (m ≫ p)) (pointImage_le_normalizer p m n hn) K.toSubgroup`

from `V^K` to the `K ∩ M(F)`-fixed vectors of the Jacquet module `V_N` is surjective.

Here `N(F)`, `M(F)` and `N̄(F)` stand for the subgroups `pointImage (n ≫ p)`,
`pointImage (m ≫ p)` and `pointImage (nbar ≫ pbar)` of `G(k)`. The theorem adds no
hypothesis to the statement: no admissibility, finite generation or finiteness of fixed
vectors of `ρ`, and no contraction hypothesis on `K` beyond its Iwahori decomposition.
Inspecting the theorem reports only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The implemented proof

The proof reduces the statement to the dynamic form of the same theorem,
`Langlands.Aubert.General.RationalPointFamily.GeneralizedJacquetLemmaStatement`
(module `Langlands.Representation.Exponents.UniformCompressionStabilizationStatement`),
proved in the Library as `RationalPointFamily.generalizedJacquetLemma` (module
`Langlands.Representation.Exponents.GeneralizedJacquetLemma`). The dynamic form is
stated for the dynamic parabolic of a cocharacter `χ` and asks for an element `g`
commuting with every point of the centralizer of `χ` and satisfying
`Jacquet.IsIwahoriContraction` for the three dynamic subgroups. The proof constructs
`χ` and `g` from the data of the statement.

After introducing the data, the proof installs `IsAffineHom G.X.hom` (from `hG`) and the
point topology on `G(k)`, as in the statement.

1. **Split component and root presentation.** The Levi `M` is connected reductive
   (`hm.isConnectedReductive`), so the first part of `splitComponentStatement` (module
   `Langlands.GroupScheme.Rational.SplitComponentProof`) gives a split component
   `a : A ⟶ M`. `parabolicRootPresentationExistence` (module
   `Langlands.GroupScheme.Rational.ParabolicRootPresentationProof`) gives a root
   presentation `pres` of `P` compatible with `a`.
2. **A contracting element.** The proof applies `representedIwahoriContraction`
   (module `Langlands.Representation.Exponents.RepresentedIwahoriContractionProof`)
   to `A`, `a`, `pres` and the parabolic and subgroup data. This includes both
   multiplication-isomorphism hypotheses, the compactness of `K`, and its Iwahori
   decomposition. The theorem gives a point `t₀ ∈ A(k)` with all restricted simple
   roots of norm `< 1` and an exponent `r₀` such that, for every `r ≥ r₀`, the image
   of `t₀ ^ r` in `G(k)` satisfies `Jacquet.IsIwahoriContraction K N(F) M(F) N̄(F)`.
   The proof takes `r = r₀` and `g = rationalPoints.map (a ≫ m ≫ p) (t₀ ^ r₀)`.
3. **A cocharacter for `P` and `M`.**
   `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi` (module
   `Langlands.GroupScheme.Rational.ParabolicLeviRealization`), applied to the Library
   proofs `parabolicDynamic` and `dynamicGeometricUnipotentRadical`, gives a cocharacter
   `χ` with `SubgroupFunctor.range p = Dynamic.parabolic χ` and
   `SubgroupFunctor.range (m ≫ p) = Dynamic.centralizer χ`.
4. **The three subgroups in dynamic form.**
   - `pointImage (n ≫ p)` is the group of `k`-points of `Dynamic.unipotent χ`, by
     `pointImage_radical_eq_dynamic` (module
     `Langlands.Representation.Exponents.ArbitraryParabolicJacquetAdmissibilityReduction`)
     with `dynamicGeometricUnipotentRadical`.
   - `pointImage (m ≫ p)` is the group of `k`-points of `Dynamic.centralizer χ`: rewrite
     with `pointImage_eq_range_carrier` (module
     `Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints`) and then with
     the Levi equality of step 3.
   - `pointImage (nbar ≫ pbar)` is the group of `k`-points of
     `Dynamic.unipotent (Dynamic.inverseCocharacter χ)`, by
     `pointImage_opposite_radical_eq_dynamic` (module
     `Langlands.Representation.Exponents.LeviJacquetContragredientStructure`) with
     `parabolicDynamic` and `oppositeDynamicParabolicUniqueness`. It uses the same Levi
     and the hypothesis `pointImage p ⊓ pointImage pbar = pointImage (m ≫ p)`.
5. **Centrality of `g`.** Every point `y` of the centralizer of `χ` lies in `M(F)` by
   step 4. `splitComponent_point_comm` (module
   `Langlands.Representation.Exponents.LeviJacquetOppositePairingStructure`) gives
   `g y = y g`, because the points of a split component of `M` are central in `M(F)`.
6. **Transport of the contraction.** Rewriting the three equalities of step 4 in the
   conclusion of step 2 gives
   `Jacquet.IsIwahoriContraction K (Dynamic.unipotent χ)(k) (Dynamic.centralizer χ)(k)
   (Dynamic.unipotent χ⁻¹)(k) g`.
7. **The dynamic lemma and transport back.** The proof applies
   `RationalPointFamily.generalizedJacquetLemma` to `χ` and `K`, supplying the
   compactness of `K` directly, the commutation and contraction properties of `g`
   from steps 5 and 6, and the smoothness of `ρ`. This gives surjectivity of
   `fixedJacquetMap` for the dynamic radical and centralizer, with the normalizer proof
   `Dynamic.centralizer_le_normalizer_unipotent χ (Over.mk (𝟙 _))`. The private lemma
   `surjective_fixedJacquetMap_of_subgroups_eq` transfers this to the target. It says
   that, for equal subgroups `N = N'` and `M = M'`, surjectivity of
   `Jacquet.fixedJacquetMap ρ N' M' h' K` implies surjectivity of
   `Jacquet.fixedJacquetMap ρ N M h K`. Its proof substitutes the equalities. The two
   normalizer proofs are then proofs of the same proposition and are equal by proof
   irrelevance.

## Relation to the literature

Renard proves the Theorem of VI.9.1 by choosing `t ∈ C_A^{++}`, a strictly contracting
element of the split component of `M`, and deducing the Theorem from the Proposition of
VI.9.1 on stability of the compressed action of `e_K ∗ δ_t ∗ e_K`. In the Library, that
deduction is carried out for dynamic parabolics by `RationalPointFamily.generalizedJacquetLemma`,
which takes the contracting element as a hypothesis. This module supplies the choice of
`t` (as `t₀ ^ r₀`, by `representedIwahoriContraction`) and the comparison of the given
parabolics `P`, `P̄` with the dynamic parabolics of a cocharacter and its inverse. It
contains no new argument about representations.

## Provenance

The theorem composes published Library theorems. The source is David Renard,
*Représentations des groupes réductifs p-adiques*, French edition dated 9 July 2026,
registered as `renard-2026-representations-groupes-reductifs-padiques`: V.5.2 (ii)
(printed p.123 / PDF p.129) for the Iwahori decomposition, and the Theorem of VI.9.1
(printed pp.195–197 / PDF pp.201–203).
