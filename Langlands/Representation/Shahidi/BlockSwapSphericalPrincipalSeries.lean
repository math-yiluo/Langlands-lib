import Langlands.Group.GL.ComplexSphericalPrincipalSeries
import Langlands.Representation.Shahidi.BlockSwapSphericalIntegral

/-! # The normalized spherical section on the rectangular block-swap domain -/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace Langlands.Shahidi

open GeneralLinear GeneralLinear.ComplexSpherical
open GeneralLinear.Iwasawa (IsUniformizingElement)
open Conductor.UnramifiedPrincipalSeries

private def blockSwapSourceRoot (a b : ℕ) :
    Fin a × Fin b ↪ Fin (a + b) × Fin (a + b) :=
  (Fin.castAddEmb b).prodMap (Fin.natAddEmb a)

private theorem permutationInversions_blockSwap (a b : ℕ) :
    permutationInversions (a + b) (blockWeylPermutation a b)⁻¹ =
      Finset.univ.map (blockSwapSourceRoot a b) := by
  ext ⟨i, j⟩
  rw [mem_permutationInversions_iff, Finset.mem_map]
  change IsInversionRoot (blockWeylPermutation a b) (i, j) ↔ _
  rw [isInversionRoot_blockWeylPermutation_iff]
  constructor
  · rintro ⟨hi, hj⟩
    let k : Fin b := ⟨j.val - a, by have := j.isLt; omega⟩
    refine ⟨(⟨i.val, hi⟩, k), Finset.mem_univ _, Prod.ext rfl (Fin.ext ?_)⟩
    exact Nat.add_sub_of_le hj
  · rintro ⟨⟨k, l⟩, -, h⟩
    change (k.castAdd b, l.natAdd a) = (i, j) at h
    cases h
    exact ⟨k.isLt, Nat.le_add_right a l.val⟩

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {a b q : ℕ} {π : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) π)
  (hq : IsResidueCardinality (F := F) q) (z : Fin (a + (b + 1)) → ℂˣ)

/-- The value of the normalized Borel spherical section at the block Weyl representative
times the integration unipotent. -/
def blockSwapSphericalSection (X : Matrix (Fin (b + 1)) (Fin a) F) : ℂ :=
  value hϖ (a + b) (sphericalSection hϖ (a + b) hq z)
    (blockWeyl a (b + 1) F * intertwiningUnipotent a (b + 1) F X)

theorem blockSwapSphericalSection_add_integral (X Y : Matrix (Fin (b + 1)) (Fin a) F)
    (hY : ∀ i j, Y i j ∈ (ValuativeRel.valuation F).integer) :
    blockSwapSphericalSection hϖ hq z (X + Y) = blockSwapSphericalSection hϖ hq z X := by
  simp only [blockSwapSphericalSection, intertwiningUnipotent_add, ← mul_assoc]
  exact sphericalSection_mul_integral hϖ (a + b) hq z _
    (intertwiningUnipotent_mem_maximalCompact Y hY)

private theorem norm_ratio_of_blockSwap_inversion
    (hz : ∀ (i : Fin a) (j : Fin (b + 1)),
      ‖((z (i.castAdd (b + 1)) / z (j.natAdd a) : ℂˣ) : ℂ)‖ < 1)
    (i j : Fin (a + (b + 1))) (hij : i < j)
    (hji : (blockWeylPermutation a (b + 1))⁻¹ j < (blockWeylPermutation a (b + 1))⁻¹ i) :
    ‖((z i / z j : ℂˣ) : ℂ)‖ < 1 := by
  have h := (mem_permutationInversions_iff _ _ (i, j)).2 ⟨hij, hji⟩
  rw [permutationInversions_blockSwap, Finset.mem_map] at h
  obtain ⟨⟨k, l⟩, -, hk⟩ := h
  change (k.castAdd (b + 1), l.natAdd a) = (i, j) at hk
  have hi : k.castAdd (b + 1) = i := congrArg Prod.fst hk
  have hj : l.natAdd a = j := congrArg Prod.snd hk
  simpa only [hi, hj] using hz k l

variable [MeasurableSpace F] [BorelSpace F]

theorem integrable_blockSwapSphericalSection (hπ : FML.ord F (π : F) = 1)
    (μF : Measure F) [μF.IsAddHaarMeasure]
    (hz : ∀ (i : Fin a) (j : Fin (b + 1)),
      ‖((z (i.castAdd (b + 1)) / z (j.natAdd a) : ℂˣ) : ℂ)‖ < 1) :
    Integrable (blockSwapSphericalSection hϖ hq z) (blockSwapMatrixMeasure a (b + 1) μF) := by
  let χ := principalSeriesExponentCharacter hϖ hq z
  have hχ : PositiveSpherical.RootCondition F (blockWeylPermutation a (b + 1))⁻¹
      (normCharacter χ) := by
    intro i j hij hji
    have h := norm_ratio_of_blockSwap_inversion z hz i j hij hji
    rw [← rootValue_principalSeriesExponentCharacter hϖ hq z, norm_rootValue] at h
    exact Units.val_lt_val.mp (NNReal.coe_lt_coe.mp h)
  have hi := integrable_blockSwap_spherical μF hπ hχ 1
  exact hi.congr (Filter.Eventually.of_forall fun X => by
    simpa only [mul_one, blockSwapSphericalSection, χ] using
      (sphericalSection_eq_spherical (m := a + b) hϖ hq z hπ
        (blockWeyl a (b + 1) F * intertwiningUnipotent a (b + 1) F X)).symm)

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology

/-- With the integer ring of volume one, the normalized spherical block-swap
integral is the product over the cross-block Satake ratios. -/
theorem integral_blockSwapSphericalSection (hπ : FML.ord F (π : F) = 1)
    (μF : Measure F) [μF.IsAddHaarMeasure]
    (hμF : μF ((ValuativeRel.valuation F).integer : Set F) = 1)
    (hz : ∀ (i : Fin a) (j : Fin (b + 1)),
      ‖((z (i.castAdd (b + 1)) / z (j.natAdd a) : ℂˣ) : ℂ)‖ < 1) :
    ∫ X, blockSwapSphericalSection hϖ hq z X ∂blockSwapMatrixMeasure a (b + 1) μF =
      ∏ i : Fin a, ∏ j : Fin (b + 1),
        gindikinKarpelevichFactor F ((z (i.castAdd (b + 1)) / z (j.natAdd a) : ℂˣ) : ℂ) := by
  have hm : intertwining μF (blockWeylPermutation a (b + 1))⁻¹
      (value hϖ (a + b) (sphericalSection hϖ (a + b) hq z)) 1 =
      ∫ X, blockSwapSphericalSection hϖ hq z X ∂blockSwapMatrixMeasure a (b + 1) μF := by
    simpa only [mul_one, blockSwapSphericalSection] using
      intertwining_blockSwap_matrix (a := a) (b := b) μF
        (value hϖ (a + b) (sphericalSection hϖ (a + b) hq z)) 1
  rw [← hm, intertwining_sphericalSection_at_one (m := a + b) hϖ hq z hπ μF _
    (norm_ratio_of_blockSwap_inversion z hz)]
  change (∏ p ∈ permutationInversions (a + (b + 1)) (blockWeylPermutation a (b + 1))⁻¹,
    (μF.real ((ValuativeRel.valuation F).integer : Set F) : ℂ) *
      gindikinKarpelevichFactor F ((z p.1 / z p.2 : ℂˣ) : ℂ)) = _
  rw [permutationInversions_blockSwap a (b + 1), Finset.prod_map]
  simp only [measureReal_def, hμF, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
  exact Fintype.prod_prod_type (fun p : Fin a × Fin (b + 1) =>
    gindikinKarpelevichFactor F ((z (p.1.castAdd (b + 1)) / z (p.2.natAdd a) : ℂˣ) : ℂ))

end Langlands.Shahidi
