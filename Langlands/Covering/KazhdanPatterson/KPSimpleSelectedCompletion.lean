import Langlands.Covering.KazhdanPatterson.KPSelectedEulerRectangle
import Langlands.Covering.KazhdanPatterson.KPSphericalComplement
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist
import Langlands.Global.Factors.HeckeTrivialEpsilonCovolume

/-! # Completion of the complementary trivial Euler quotient

See `KPSimpleSelectedCompletion.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global hiding InfinitePlace
open Langlands.Global.CompletionPadic Langlands.Global.HeckeEulerProduct
open Langlands.Global.HeckeFunctionalEquation LocalFactor.Archimedean LocalFactor.PadicAbelian
open NumberField (InfinitePlace)
open scoped NNReal

universe u

variable {K : Type u} [Field K] [NumberField K]

private theorem trivialReal_denominator {v : InfinitePlace K} (hv : v.IsReal)
    {d : RealCharacterData} (hd : IsRealCharacterPresentation hv ((1 : HeckeCharacter K).infiniteComponent v) d)
    (z : ℂ) : d.lFactor.denominator z = (Complex.Gammaℝ z)⁻¹ := by
  have h (x : ℝˣ) : (d.character x : ℂ) = trivialRealCharacterData.character x := by
    let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
    let y := Units.map e.symm.toMonoidHom x
    have he : Units.map e.toMonoidHom y = x := by ext; simp [e, y]
    have h := (hd y).trans (isRealCharacterPresentation_trivial hv y).symm
    change d.character (Units.map e.toMonoidHom y) = _ at h
    rw [he] at h
    exact congrArg Units.val h
  have hD := realCharacterData_lFactor_denominator_eq_of_twist (a := 0)
    (d := trivialRealCharacterData) (d' := d) (fun x => by simpa using h x) z
  simpa [trivialRealCharacterData, RealCharacterData.lFactor, realTateL,
    LocalFactor.ReciprocalEntire.shift, gammaReal] using hD

private theorem trivialComplex_denominator {v : InfinitePlace K} (hv : v.IsComplex)
    {d : ComplexCharacterData} (hd : IsComplexCharacterPresentation hv ((1 : HeckeCharacter K).infiniteComponent v) d)
    (z : ℂ) : d.lFactor.denominator z = (Complex.Gammaℂ z)⁻¹ := by
  have h (x : ℂˣ) : (d.character x : ℂ) = trivialComplexCharacterData.character x := by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
    let y := Units.map e.symm.toMonoidHom x
    have he : Units.map e.toMonoidHom y = x := by ext; simp [e, y]
    have h := (hd y).trans (isComplexCharacterPresentation_trivial hv y).symm
    change d.character (Units.map e.toMonoidHom y) = _ at h
    rw [he] at h
    exact congrArg Units.val h
  have hD := complexCharacterData_lFactor_denominator_eq_of_twist (a := 0)
    (d := trivialComplexCharacterData) (d' := d) (fun x => by simpa using h x) z
  simpa [trivialComplexCharacterData, ComplexCharacterData.lFactor, complexTateL,
    LocalFactor.ReciprocalEntire.shift, gammaComplex] using hD

private theorem trivial_coeff (v : FinitePlace K) (z : ℂ) :
    coeff (1 : HeckeCharacter K) v z = spectralVariable (topologicalData v) z := by
  have h : (topologicalData v).multiplicativeConductor ((1 : HeckeCharacter K).finiteComponent v) = 0 :=
    ((topologicalData v).multiplicativeConductor_eq_zero_iff _).mpr (fun _ _ => rfl)
  rw [coeff, ite_eq_left h]
  exact one_mul _

private theorem complementDenominator_div_eq_selectedEulerProductRatio
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (hR : ∀ v, IsRealCharacterPresentation v.2 ((1 : HeckeCharacter K).infiniteComponent v.1) (dR v))
    (hC : ∀ v, IsComplexCharacterPresentation v.2 ((1 : HeckeCharacter K).infiniteComponent v.1) (dC v))
    (S : Finset (FinitePlace K)) (z : ℂ) :
    kpSphericalComplementDenominator 1 dR dC S z /
      kpSphericalComplementDenominator 1 dR dC S (z + 1) = kpSelectedEulerProductRatio S z := by
  classical
  let e : {v : InfinitePlace K // v.IsReal} ⊕ {v : InfinitePlace K // v.IsComplex} ≃ InfinitePlace K :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight
      fun _ => InfinitePlace.not_isReal_iff_isComplex.symm)).trans (Equiv.sumCompl _)
  have he (z : ℂ) :
      (∏ v, (dR v).lFactor.denominator z) * (∏ v, (dC v).lFactor.denominator z) =
        ∏ w : InfinitePlace K, (kpInfiniteGamma w z)⁻¹ := by
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro v _
      simpa [e, kpInfiniteGamma, v.2] using trivialReal_denominator v.2 (hR v) z
    · apply Finset.prod_congr rfl
      intro v _
      simpa [e, kpInfiniteGamma, InfinitePlace.not_isReal_iff_isComplex.mpr v.2] using
        trivialComplex_denominator v.2 (hC v) z
  simp only [kpSphericalComplementDenominator, he, trivial_coeff, kpSelectedEulerProductRatio,
    Fintype.prod_sum_type, kpSelectedEulerRatio, kpFiniteEulerRatio]
  rw [mul_div_mul_comm, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
    ← Finset.prod_coe_sort S]
  congr 1
  apply Finset.prod_congr rfl
  intro w _
  simp [div_eq_mul_inv, mul_comm]

/-- The selected Euler multiplier is the factor needed to complete the
complementary spherical quotient of the trivial Hecke character. -/
def KPSimpleSelectedCompletionStatement : Prop :=
  ∀ (Λ : ℂ → ℂ), (1 : HeckeCharacter K).IsCompletedLFunction Λ →
  ∃ B : ℝ, ∀ (S : Finset (FinitePlace K)) (z : ℂ), B < z.re →
    Λ z ≠ 0 ∧
    Λ (1 + z) * kpPartialSphericalFactor (1 : HeckeCharacter K) S z =
      Λ z * kpSelectedEulerProductRatio S z

set_option maxHeartbeats 850000 in
/-- Split the completed Euler product into the selected factors and its complement. -/
theorem kpSimpleSelectedCompletion : KPSimpleSelectedCompletionStatement (K := K) := by
  intro Λ hΛ
  classical
  obtain ⟨-, B₀, dR, dC, hR, hC, hfull⟩ := hΛ
  obtain ⟨B₁, hpartial⟩ := exists_hasProd_lFactor_subtype (1 : HeckeCharacter K)
  obtain ⟨B₂, hratio⟩ := exists_hasProd_kpPartialSphericalFactor (1 : HeckeCharacter K)
  let B := max (max B₀ B₁) (max B₂ 0)
  let D := kpSphericalComplementDenominator 1 dR dC
  have heuler (S : Finset (FinitePlace K)) (z : ℂ) (hz : B < z.re) :
      HasProd (fun v : {v : FinitePlace K // v ∉ S} =>
        lFactor (topologicalData v.1) ((1 : HeckeCharacter K).finiteComponent v.1) z)
        (Λ z * D S z) ∧ Λ z * D S z ≠ 0 := by
    have hz₀ := (le_max_left B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ 0)) |>.trans_lt hz
    have hz₁ := (le_max_right B₀ B₁).trans (le_max_left (max B₀ B₁) (max B₂ 0)) |>.trans_lt hz
    have hzpos := (le_max_right B₂ 0).trans (le_max_right (max B₀ B₁) (max B₂ 0)) |>.trans_lt hz
    obtain ⟨P, hPne, hP⟩ := hpartial (S : Set (FinitePlace K))ᶜ z hz₁
    have h := ((S.hasProd (fun v => lFactor (topologicalData v) ((1 : HeckeCharacter K).finiteComponent v) z)).mul_compl hP).unique
      (hfull z hz₀)
    let Q := ∏ v ∈ S, (1 - spectralVariable (topologicalData v) z)
    have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ hv => by
      have he : spectralVariable (topologicalData v) z = 1 := (sub_eq_zero.mp hv).symm
      have hn : ‖spectralVariable (topologicalData v) z‖ < 1 := by
        rw [norm_spectralVariable]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v) (neg_neg_of_pos hzpos)
      rw [he, norm_one] at hn
      exact (lt_irrefl _ hn).elim
    rw [show (∏ v ∈ S, lFactor (topologicalData v) ((1 : HeckeCharacter K).finiteComponent v) z) = Q⁻¹ by
      simp only [Q, lFactor_eq, trivial_coeff, Finset.prod_inv_distrib]] at h
    have hEq : P = Λ z * D S z := by
      calc
        P = Q * (Q⁻¹ * P) := (mul_inv_cancel_left₀ hQ P).symm
        _ = Λ z * D S z := by
          rw [h]
          simp only [D, kpSphericalComplementDenominator, Q, trivial_coeff]
          ring
    rw [← hEq]
    exact ⟨hP, hPne⟩
  refine ⟨B, fun S z hz => ?_⟩
  have hshift : B < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  obtain ⟨h₀, h₀ne⟩ := heuler S z hz
  obtain ⟨h₁, h₁ne⟩ := heuler S (z + 1) hshift
  have hb₂ := (le_max_left B₂ 0).trans (le_max_right (max B₀ B₁) (max B₂ 0)) |>.trans_lt hz
  have hquot := (hratio S z hb₂).1.unique ((h₀.div₀ h₁ h₁ne).congr_fun fun v => by
    rw [finiteTateFactor_mul_normPower, finiteTateFactor_mul_normPower, zero_add, add_comm 1 z])
  refine ⟨left_ne_zero_of_mul h₀ne, ?_⟩
  rw [add_comm 1 z, hquot, mul_div_mul_comm, ← mul_assoc, mul_div_cancel₀ _ (left_ne_zero_of_mul h₁ne),
    complementDenominator_div_eq_selectedEulerProductRatio dR dC hR hC S z]

end Langlands.KazhdanPatterson
