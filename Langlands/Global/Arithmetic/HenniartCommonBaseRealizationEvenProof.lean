import Langlands.Global.Arithmetic.HenniartCommonBaseRealizationEvenStatement
import Langlands.Global.Arithmetic.HenniartCommonBaseRealizationProof

/-! # Even real degree of the common CM base -/

set_option autoImplicit false

universe uF

namespace Langlands.Global

open NumberField CMRealization FieldRealization LocalFactor.CommonClosure GeneralPosition Harris

/-- The common CM model contains the square root of the positive nonsquare
rational used to distinguish the two places. -/
theorem henniartCommonBaseRealizationEven : HenniartCommonBaseRealizationEvenStatement.{uF} := by
  intro p hp F M
  let _ := F.canonicalTopology
  obtain ⟨Ω, _, _, _, _, _, aΩ, tΩ⟩ :=
    exists_galois_extension ((galoisClosure F M).asPadicField (p := p))
  let _ : Algebra ℚ_[p] (galoisClosure F M).field :=
    ((galoisClosure F M).asPadicField (p := p)).algebra
  have : IsScalarTower ℚ_[p] F.Carrier (galoisClosure F M).field :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra F.Carrier Ω :=
    ((algebraMap (galoisClosure F M).field Ω).comp
      (algebraMap F.Carrier (galoisClosure F M).field)).toAlgebra
  have : IsScalarTower F.Carrier (galoisClosure F M).field Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℚ_[p] F.Carrier Ω :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply ℚ_[p] (galoisClosure F M).field Ω,
        IsScalarTower.algebraMap_apply ℚ_[p] F.Carrier (galoisClosure F M).field]
      rfl
  let _ : Algebra (cmModel p Ω) Ω := (cmModelEmbedding p Ω).toRingHom.toAlgebra
  have hNeg : sqrtNeg p Ω ∈ modelField p Ω (cmModel p Ω) F.Carrier :=
    mem_modelField_of_padic p Ω (cmModel p Ω) F.Carrier (cmModelEmbedding_sqrtNeg p Ω)
  have : IsCMField (modelField p Ω (cmModel p Ω) F.Carrier) :=
    isCMField_of_sq_neg (M := cmModel p Ω)
      (modelField_central p Ω (cmModel p Ω) F.Carrier (conjQ (cmModel p Ω)) conjQ_central)
      (negSq_neg p) (x := ⟨sqrtNeg p Ω, hNeg⟩)
      ((algebraMap (modelField p Ω (cmModel p Ω) F.Carrier) (cmModel p Ω)).injective (by
        rw [map_pow, ← IsScalarTower.algebraMap_apply]
        exact sqrtNeg_sq p Ω))
  have hPos : sqrtPos p Ω ∈ modelField p Ω (cmModel p Ω) F.Carrier :=
    mem_modelField_of_padic p Ω (cmModel p Ω) F.Carrier (cmModelEmbedding_sqrtPos p Ω)
  have hNonsquare : ¬ IsSquare (posSq p Ω) := fun ⟨r, hr⟩ =>
    posSq_not_isSquare p Ω ⟨algebraMap ℚ _ r, by rw [hr, map_mul]⟩
  have hEven : HasEvenRealDegree (modelField p Ω (cmModel p Ω) F.Carrier) :=
    hasEvenRealDegree_of_sq_pos (posSq_pos p Ω) hNonsquare (x := ⟨sqrtPos p Ω, hPos⟩)
      ((algebraMap (modelField p Ω (cmModel p Ω) F.Carrier) (cmModel p Ω)).injective (by
        rw [map_pow, ← IsScalarTower.algebraMap_apply]
        exact sqrtPos_sq p Ω))
  have configurations := pairedPlaceConfiguration_of_le F M Ω (cmModel p Ω)
    (cmModelEmbedding_adjoin p Ω) (negSq_neg p) (posSq_pos p Ω) (negSq_isSquare p)
    (sqrtNeg_sq p Ω) (sqrtPos_sq p Ω) (cmModelEmbedding_sqrtNeg p Ω)
    (cmModelEmbedding_sqrtPos p Ω) (flipPos p Ω) (flipPos_central p Ω)
    (flipPos_sqrtNeg p Ω) (flipPos_sqrtPos p Ω)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, P₀, _, _, _, _, hConf₀, hPlace₀, hEmbed₀⟩ :=
    configurations M le_rfl
  have hContinuous : Continuous P₀.iso ∧ Continuous P₀.iso.symm := by
    unfold IsPairedPlaceConfiguration at hConf₀
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hPlaces, -⟩ := hConf₀
    exact ⟨(hPlaces P₀ (by simp)).2.1, (hPlaces P₀ (by simp)).2.2.1⟩
  refine ⟨modelField p Ω (cmModel p Ω) F.Carrier, inferInstance, inferInstance, inferInstance,
    P₀.v, P₀.iso, hContinuous.1, hContinuous.2, hEven, ?_⟩
  intro F' hF'
  obtain ⟨E', L, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ,
    hConf, hPlace, hEmbed⟩ := configurations F' hF'
  refine ⟨E', L, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, K₀, P, Ps, φ, φs, θ, hConf, ?_, ?_⟩
  · exact IsDedekindDomain.HeightOneSpectrum.ext
      (Ideal.ext fun b => (hPlace b).trans (hPlace₀ b).symm)
  · intro x
    rw [hEmbed, hEmbed₀]

end Langlands.Global
