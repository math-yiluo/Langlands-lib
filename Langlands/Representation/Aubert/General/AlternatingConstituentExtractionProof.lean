import Langlands.Representation.Aubert.General.AlternatingConstituentExtractionStatement
import Langlands.Representation.Filtration.ExactConstituentMultiplicity
import Langlands.Representation.Smooth.IrreducibleGrothendieckProof

/-! # Proof: constituents detected by the unadjusted alternating operator -/

noncomputable section

namespace Langlands.Aubert.General

open CategoryTheory SmoothRep SmoothRep.IrreducibleGrothendieckProof
open Langlands.VirtualRepresentation FiniteLengthGrothendieckGroup

universe uI uG uV

/-- A nonzero coefficient of an irreducible after an integer-linear map on the exact
Grothendieck group comes from an irreducible subquotient of the input. -/
theorem exists_irreducible_subquotient_of_linear_coefficient_ne_zero
    {G : Type uG} [Group G] [TopologicalSpace G]
    (L : FiniteLengthGrothendieckGroup.{0, uG, uV} ℂ G →ₗ[ℤ] ℤ)
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.HasFiniteLength)
    (hne : L (ofRepresentation A hA) ≠ 0) :
    ∃ (Z : SmoothRep.{0, uG, uV} ℂ G) (hZ : Z.IsIrreducible),
      SmoothRep.IsSubquotient Z A ∧
        L (ofRepresentation Z (hasFiniteLength_of_isIrreducible hZ)) ≠ 0 := by
  classical
  let x := ofRepresentation A hA
  let m := factorMap x
  let b := realizeIrreducibles.{0, uG, uV} ℂ G
  have hExpand : x = ∑ c ∈ m.support, m c • b (generator c) := by
    calc
      x = b m := (LinearMap.congr_fun realize_comp_factorMap x).symm
      _ = ∑ c ∈ m.support, m c • b (generator c) := by
        conv_lhs => rw [← Finsupp.sum_single m]
        rw [map_finsuppSum]
        apply Finset.sum_congr rfl
        intro c _
        change b (Finsupp.single c (m c)) = _
        have he : Finsupp.single c (m c) = m c • generator c := by simp [generator]
        rw [he, map_smul]
  have hImage : L x = ∑ c ∈ m.support, m c * L (b (generator c)) := by
    conv_lhs => rw [hExpand]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hsum : ∑ c ∈ m.support, m c * L (b (generator c)) ≠ 0 := hImage ▸ hne
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨Z, hZ, rfl⟩ := IrreducibleIsoClass.exists_eq c
  have hZfl := hasFiniteLength_of_isIrreducible hZ
  have hmpos : 0 < m (irreducibleIsoClass Z hZ) :=
    lt_of_le_of_ne (factorMap_coefficient_nonneg A hA _) (Ne.symm (left_ne_zero_of_mul hc))
  refine ⟨Z, hZ, (factorMap_coefficient_pos_iff A hA Z hZ).1 hmpos, ?_⟩
  have h2 := right_ne_zero_of_mul hc
  rwa [show b (generator (irreducibleIsoClass Z hZ)) = ofRepresentation Z hZfl from
    realizeIrreducibles_generator_irreducibleIsoClass Z hZ hZfl] at h2

/-- Constituents detected by the unadjusted alternating operator. -/
theorem alternatingConstituentExtraction :
    AlternatingConstituentExtractionStatement.{uI, uG, uV} := by
  intro G _ _ _ _ ι _ P M U h hU hfl A hA X hX hne
  classical
  let L : FiniteLengthGrothendieckGroup.{0, uG, max uG uV} ℂ G →ₗ[ℤ] ℤ :=
    (Finsupp.lapply (irreducibleIsoClass X hX)).comp
      (factorMap.comp (alternatingOperator P M U h hU hfl))
  obtain ⟨Z, hZ, hZA, hLZ⟩ :=
    exists_irreducible_subquotient_of_linear_coefficient_ne_zero L A hA hne
  refine ⟨Z, hZ, hZA, ?_⟩
  have hZfl := hasFiniteLength_of_isIrreducible hZ
  have hexp : L (ofRepresentation Z hZfl) =
      ∑ I : Finset ι, (-1 : ℤ) ^ I.card *
        factorMap (ofRepresentation ((inductionJacquetFunctor.{uG, uV} (h I) (hU I)).obj Z)
          (inductionJacquet_hasFiniteLength P M U h hU hfl I Z hZfl))
          (irreducibleIsoClass X hX) := by
    simp only [L, LinearMap.comp_apply, alternatingOperator_ofRepresentation, map_sum,
      map_zsmul, Finsupp.lapply_apply, smul_eq_mul]
  obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hexp ▸ hLZ)
  refine ⟨I, (factorMap_coefficient_pos_iff _
    (inductionJacquet_hasFiniteLength P M U h hU hfl I Z hZfl) X hX).1 ?_⟩
  exact lt_of_le_of_ne (factorMap_coefficient_nonneg _ _ _) (Ne.symm (right_ne_zero_of_mul hI))

end Langlands.Aubert.General
