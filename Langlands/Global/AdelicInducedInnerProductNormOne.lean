import Langlands.Global.LocalWavePacketMainTermCoordinateChange
import Langlands.Global.AdelicInducedInnerProductIntegrable

/-! # The norm-one realization of the induced inner product -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate NNReal ENNReal

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme Automorphic.GroupSchemeFunctions
open InducedInnerProductSesquilinear InducedInnerProductGram InducedInnerProductCoordinates
open PositiveRealTorus RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

/-- The compact average of the norm-one Levi pairing of two inducing functions. -/
def normOneInducedInnerProduct (K : Subgroup (AdelicGroupPoints F G))
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G))) (p : P ⟶ G) (l : M ⟶ P)
    (φ ψ : AdelicGroupPoints F G → ℂ) : ℂ :=
  ∫ k : K, ∫ q : NormOneRationalQuotient F M,
    φ (map F P G p (map F M P l q.out.val) * k.val) *
      conj (ψ (map F P G p (map F M P l q.out.val) * k.val))
    ∂normOneRationalQuotientHaarMeasure F M ∂compactHaarProbability F G K hKc

set_option maxHeartbeats 2300000 in
/-- The weighted induced inner product is a positive multiple of its norm-one
realization, with the same multiple for every pair of inducing functions. -/
theorem exists_inducedInnerProduct_eq_mul_normOneInducedInnerProduct
    (K : Subgroup (AdelicGroupPoints F G)) (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
    {p : P ⟶ G} {l : M ⟶ P} (hl : IsRationalLeviSubgroup l)
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]
    {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P)
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβ1 : ∫ y, β y = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ ψ : AdelicGroupPoints F G → ℂ},
      Continuous φ → Continuous ψ →
      IsLeftInvariantUnder F G (parabolicLeviRationalImage F p l) φ →
      IsLeftInvariantUnder F G (parabolicLeviRationalImage F p l) ψ →
      IsSplitComponentEquivariant p l φ → IsSplitComponentEquivariant p l ψ →
      inducedInnerProduct K hKc p l μM e β φ ψ =
        (C : ℂ) * normOneInducedInnerProduct K hKc p l φ ψ := by
  have hM := hl.isConnectedReductive
  have hi := canonical_characterRestrict_injective F M centralSplitTorusCharacter hM
  have := canonical_finiteIndex F M hM
  obtain ⟨I, hIfin, ⟨e₀⟩⟩ := (isSplitComponent_canonicalComponent F M).1.1.1
  let := Fintype.ofFinite I
  let T := canonicalTorus F M
  let Ac := canonicalComponent F M
  have hc : IsCentral Ac := (isSplitComponent_canonicalComponent F M).1.2
  let νA := normalizedPositiveHaarMeasure F M T Ac hi I e₀ hc
  let b (a : intrinsicSubgroup F T) : ℝ :=
    β (parameterCoordinates F P e (characterLog F P (map F M P l (positivePointMap F M T Ac a))))
  let c := Measure.haarScalarFactor μM (Measure.haar : Measure (AdelicGroupPoints F M))
  have hcpos : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hb : 0 < ∫ a, b a ∂νA := integral_positive_weight_pos l e T Ac hi I e₀ hl hc hβ1
  refine ⟨(c : ℝ) * (∫ a, b a ∂νA), mul_pos (NNReal.coe_pos.mpr hcpos) hb, ?_⟩
  intro φ ψ hφc hψc hφinv hψinv hφcov hψcov
  let Γ := rationalSubgroup F M
  let Γ₁ := rationalNormOneSubgroup F M
  have hν : LeftCosetSpace.discreteQuotientMeasure Γ (isDiscrete_rationalSubgroup F M) μM =
      c • LeftCosetSpace.discreteQuotientMeasure Γ (isDiscrete_rationalSubgroup F M) Measure.haar := by
    have hμ : μM = c • (Measure.haar : Measure (AdelicGroupPoints F M)) :=
      Measure.isMulLeftInvariant_eq_smul μM Measure.haar
    rw [hμ]
    unfold LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    rw [Measure.restrict_smul, Measure.map_smul _ (LeftCosetSpace.measurable_mk _).aemeasurable]
  let w (g : AdelicGroupPoints F G) (m : normOneSubgroup F M) : ℂ :=
    φ (map F P G p (map F M P l m.val) * g) * conj (ψ (map F P G p (map F M P l m.val) * g))
  have hquot (g : AdelicGroupPoints F G) :
      ∫ q : NormOneRationalQuotient F M, w g q.out ∂normOneRationalQuotientHaarMeasure F M =
        ∫ m in normOneDomain (M := M), w g m ∂Measure.haar := by
    have hpoint : Continuous (fun m : normOneSubgroup F M => map F P G p (map F M P l m.val) * g) :=
      ((map F P G p).continuous.comp ((map F M P l).continuous.comp continuous_subtype_val)).mul
        continuous_const
    have hwc : Continuous (w g) := (hφc.comp hpoint).mul (Complex.continuous_conj.comp (hψc.comp hpoint))
    have hwinv : ∀ a ∈ Γ₁, ∀ m, w g (a * m) = w g m := by
      intro a ha m
      obtain ⟨q, hq⟩ := ha
      have hq' : rational F M q = a.val := congrArg Subtype.val hq
      have hmem : map F P G p (map F M P l a.val) ∈ parabolicLeviRationalImage F p l := by
        refine ⟨q, ?_⟩
        change map F M G (l ≫ p) (rational F M q) = _
        rw [map_comp_apply_of_hom, hq']
      simp only [w, Subgroup.coe_mul, map_mul, mul_assoc, hφinv _ hmem, hψinv _ hmem]
    have hmeasure : normOneRationalQuotientHaarMeasure F M =
        Measure.map (LeftCosetSpace.mk Γ₁)
          (Measure.haar.restrict (normOneDomain (M := M))) := rfl
    rw [hmeasure, integral_map (LeftCosetSpace.measurable_mk Γ₁).aemeasurable
      (continuous_out Γ₁ (w g) hwc hwinv).aestronglyMeasurable]
    simp only [out_mk_apply Γ₁ (w g) hwinv]
  have hf (g : AdelicGroupPoints F G) (a : intrinsicSubgroup F T) (m : normOneSubgroup F M) :
      kernel p l e β φ ψ g (positivePointMap F M T Ac a * m.val) = (b a : ℂ) * w g m := by
    rw [kernel_splitComponent_mul e β hφcov hψcov
      (mem_canonicalSubgroup_positivePointMap a) g m.property,
      InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne
        (-modulusParameter F P) l m.property, one_mul]
  unfold inducedInnerProduct normOneInducedInnerProduct
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  change (∫ q : RationalQuotient F M, kernel p l e β φ ψ k.val q.out
      ∂LeftCosetSpace.discreteQuotientMeasure Γ (isDiscrete_rationalSubgroup F M) μM) = _
  rw [hν, integral_smul_nnreal_measure,
    integral_rationalQuotient_haar T Ac hi I e₀ hc _ _ (w k.val) (hf k.val)
      (fun a ha m => kernel_rational_mul e β hφinv hψinv ha k.val m)
      (continuous_kernel p l e β (ξ := fun _ : AdelicGroupPoints F M => k.val) (τ := id)
        continuous_const continuous_id hβc hφc hψc),
    integral_complex_ofReal, ← hquot, NNReal.smul_def, Complex.real_smul, Complex.ofReal_mul]
  exact (mul_assoc _ _ _).symm

end Langlands.Global.AdelicGroupPoints
