import Langlands.GroupScheme.Rational.AnisotropicTorusCompactness
import Langlands.GroupScheme.Rational.NumberFieldTypeE6CubicSplitIsotropy
import Langlands.GroupScheme.SimplyConnected.TypeF4LongRootSubgroupProof

/-! # Anisotropic factors of rank at most seven over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

private theorem not_isAnisotropic_of_typeD_rankSeven
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    {F : Type u} [Field F] [NumberField F] (hF : IsTotallyComplex F)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : TitsIndexData G) {n : ℕ} (hn : 4 ≤ n) (e : d.Vertex ≃ Fin n)
    (hsc : IsSimplyConnected G) (habs : IsAbsolutelyAlmostSimple G)
    (hD : ∀ a b, d.cartan a b = CartanMatrix.D n (e a) (e b)) : ¬ IsAnisotropic G := by
  rcases eq_or_lt_of_le hn with he | hlt
  · subst n
    by_cases hl : ∃ a, e a ≠ 1 ∧ ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, d.star σ a = a
    · obtain ⟨a, ha, hfix⟩ := hl
      exact numberFieldTotallyComplexClassicalTypeDIsotropy F hF G d 4 (d.d4NumberingAt e a) le_rfl
        hsc habs (d.d4NumberingAt_cartan e hD a ha)
        (d.star_fixes_nonfork_of_D4_fixed_leaf e hD a ha hfix)
    · push Not at hl
      exact hTri F hF G d e hsc habs hD hl
  · exact numberFieldTotallyComplexClassicalTypeDIsotropy F hF G d n e hn hsc habs hD
      (d.star_fixes_nonfork_of_D hlt e hD)

/-- Assuming trialitarian D₄ isotropy, an anisotropic simply connected absolutely
almost-simple group of rank at most seven outside type A over a totally complex
number field has Cartan type E₆ or E₇. -/
theorem TitsIndexData.hasCartanMatrix_E6_or_E7_of_rankSeven_anisotropic_nonTypeA
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    {F : Type u} [Field F] [NumberField F] (hF : IsTotallyComplex F)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : TitsIndexData G) (hsc : IsSimplyConnected G) (habs : IsAbsolutelyAlmostSimple G)
    (hAni : IsAnisotropic G) (hrank : Nat.card d.Vertex ≤ 7)
    (hA : ¬ ∃ n : ℕ, d.HasCartanMatrix (CartanMatrix.A n)) :
    d.HasCartanMatrix (CartanMatrix.E 6) ∨ d.HasCartanMatrix (CartanMatrix.E 7) := by
  have hle {n : ℕ} (e : d.Vertex ≃ Fin n) : n ≤ 7 := by
    rwa [Nat.card_congr e, Nat.card_fin] at hrank
  rcases absolutelyAlmostSimpleCartanClassification F G d habs with
    ⟨n, _, h⟩ | ⟨n, hn, e, h⟩ | ⟨n, hn, e, h⟩ | ⟨n, hn, e, h⟩ |
    h | h | ⟨e, _⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · exact (hA ⟨n, h⟩).elim
  · exact (d.not_isAnisotropic_of_typeB_totallyComplex hF hsc habs hn e h hAni).elim
  · exact (d.not_isAnisotropic_of_typeC_totallyComplex hF hsc habs hn e h hAni).elim
  · exact (not_isAnisotropic_of_typeD_rankSeven hTri hF d hn e hsc habs h hAni).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact ((by decide : ¬ 8 ≤ 7) (hle e)).elim
  · obtain ⟨H, j, _, hj, _, hscH, habsH, _, _, dH, eH, hD⟩ :=
      typeF4LongRootSubgroup F G d e hsc habs h d.pinning.torus d.pinning.inclusion d.maximalTorus
    exact (not_isAnisotropic_of_typeD_rankSeven hTri hF dH le_rfl eH hscH habsH hD
      (hAni.of_isClosedSubgroup hj)).elim
  · have he := d.splitRank_eq_two_of_typeG2_totallyComplex hF hsc habs e h
    rw [show splitRank G = 0 from hAni] at he
    exact ((by decide : (0 : ℕ∞) ≠ 2) he).elim

/-- Over totally complex number fields, trialitarian D₄ isotropy forces every
anisotropic simply connected absolutely almost-simple group of rank at most
seven to have type A, E₆ or E₇. -/
def NumberFieldTotallyComplexAnisotropicRankSevenStatement : Prop :=
  NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u} →
    ∀ (F : Type u) [Field F] [NumberField F], IsTotallyComplex F →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G),
        IsSimplyConnected G → IsAbsolutelyAlmostSimple G → IsAnisotropic G →
        Nat.card d.Vertex ≤ 7 → (¬ ∃ n : ℕ, d.HasCartanMatrix (CartanMatrix.A n)) →
        d.HasCartanMatrix (CartanMatrix.E 6) ∨ d.HasCartanMatrix (CartanMatrix.E 7)

theorem numberFieldTotallyComplexAnisotropicRankSeven :
    NumberFieldTotallyComplexAnisotropicRankSevenStatement.{u} := by
  intro hTri F _ _ hF G _ _ d hsc habs hAni hrank hA
  exact d.hasCartanMatrix_E6_or_E7_of_rankSeven_anisotropic_nonTypeA hTri hF hsc habs hAni hrank hA

end Langlands.GroupScheme
