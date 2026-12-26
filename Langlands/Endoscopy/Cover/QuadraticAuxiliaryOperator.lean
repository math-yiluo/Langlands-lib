import Langlands.Endoscopy.Cover.QuadraticAuxiliaryTest

/-! # Equality of elliptic auxiliary transfer operators -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 RealSheets MeasureTheory
open Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_moduleTopology
  extension_ring extension_t2 relative_topologicalGroup torus_isTopologicalGroup torus_t2
  torus_compact sl2_locallyCompact
attribute [local instance high] torusTopology

open Data.SL2EllipticTorus

section Real

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (a : ℝˣ) (t : ℝˣ) {u : ℝˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)

/-- Compare the underlying functions of transfers with possibly different twists. -/
def realAuxiliaryOperator : groupTests →ₗ[ℂ] ((Extension d)ˣ → ℂ) :=
  (auxiliarySpace (auxiliaryTwist hr).toMonoidHom).subtype.comp
    ((realAuxiliaryTests (auxiliaryTwist hr).toMonoidHom).subtype.comp
      (realWeilAuxiliaryTransfer a μ dt t hr))

variable (a' : ℝˣ) (t' : ℝˣ) {u' : ℝˣ} {r' : Relative d u' → ℂˣ × ℂˣ}
  (hr' : IsAuxiliaryCocycle (parity d u').ker (parity_index d u') r')

private theorem realAuxiliaryOperator_of_scaled
    (he : scaledAuxiliaryTwist hr t (realLambda a) = scaledAuxiliaryTwist hr' t' (realLambda a')) :
    realAuxiliaryOperator μ dt a t hr = realAuxiliaryOperator μ dt a' t' hr' := by
  obtain ⟨hc,hη⟩ := (scaledAuxiliaryTwist_eq_iff hr t _ hr' t' _ ((realLambda_sq a).trans (weight_neg_one d).symm)).mp he
  have hn := auxiliaryNormalization_ne_zero ((realLambda_sq a).trans (weight_neg_one d).symm) t
  apply LinearMap.ext
  intro f
  funext y
  have h := realTransfer_cross_mul μ dt a t a' t' f (hilbertMap d y)
  rw [← hc] at h
  change (realTransfer a μ dt t f).val (hilbertMap d y) * (auxiliaryTwist hr y : ℂ) =
    (realTransfer a' μ dt t' f).val (hilbertMap d y) * (auxiliaryTwist hr' y : ℂ)
  rw [mul_left_cancel₀ hn h, auxiliaryTwist, hη]
  rfl

/-- Restricting to one prescribed family of regular stable integrals still
recovers the scaled auxiliary twists. -/
theorem realAuxiliaryOperator_fixed_iff (f₀ : groupTests) :
    (∀ f, SameRealRegularIntegrals μ f f₀ →
      realAuxiliaryOperator μ dt a t hr f = realAuxiliaryOperator μ dt a' t' hr' f) ↔
    scaledAuxiliaryTwist hr t (realLambda a) = scaledAuxiliaryTwist hr' t' (realLambda a') := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩ := exists_realWeilAuxiliaryTest μ dt f₀
    have h₁ := he a t u r hr
    have h₂ := he a' t' u' r' hr'
    exact h₁.symm.trans ((h f hf).trans h₂)
  · intro he f _
    rw [realAuxiliaryOperator_of_scaled μ dt a t hr a' t' hr' he]

theorem realAuxiliaryOperator_eq_iff :
    realAuxiliaryOperator μ dt a t hr = realAuxiliaryOperator μ dt a' t' hr' ↔
    scaledAuxiliaryTwist hr t (realLambda a) = scaledAuxiliaryTwist hr' t' (realLambda a') := by
  refine ⟨fun he => ?_, realAuxiliaryOperator_of_scaled μ dt a t hr a' t' hr'⟩
  exact (realAuxiliaryOperator_fixed_iff μ dt a t hr a' t' hr' 0).mp (fun f _ => by rw [he])

theorem realAuxiliaryOperator_iff_whittaker {χ χ' : (Extension d)ˣ →ₜ* ℂˣ}
    (hχ : IsChi d χ.toMonoidHom) (hχ' : IsChi d χ'.toMonoidHom)
    (hu : u ∉ normSubgroup d) (hu' : u' ∉ normSubgroup d) (s s' : ℝˣ) :
    realAuxiliaryOperator μ dt a t hr = realAuxiliaryOperator μ dt a' t' hr' ↔
    auxiliaryWhittaker hχ hr s AbsoluteValue.abs t (realLambda a) =
      auxiliaryWhittaker hχ' hr' s' AbsoluteValue.abs t' (realLambda a') :=
  (realAuxiliaryOperator_eq_iff μ dt a t hr a' t' hr').trans
    (scaledAuxiliaryTwist_iff_whittaker hr t _ hr' t' _ hχ hχ' (localStatement.2.1 d).1 hu hu'
      _ s s' ((realLambda_sq a).trans (weight_neg_one d).symm) ((realLambda_sq a').trans (weight_neg_one d).symm))

/-- Joint change of the additive character, pinning and embedding. -/
theorem realAuxiliaryOperator_scale_iff (hu : u ∉ normSubgroup d)
    {r₂ : Relative d u → ℂˣ × ℂˣ}
    (hr₂ : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r₂) (c k : ℝˣ) :
    realAuxiliaryOperator μ dt (c * a) (k * t) hr₂ = realAuxiliaryOperator μ dt a t hr ↔
    k / c ∈ normSubgroup d ∧
      ∃ p : ℂˣ × ℂˣ, ∀ g : endoscopicGroup (parity d u).ker (parity_index d u),
        auxiliaryEmbedding _ _ hr₂ (parity_open d u) g = SemidirectProduct.inl p *
          auxiliaryEmbedding _ _ hr (parity_open d u) g * (SemidirectProduct.inl p)⁻¹ := by
  rw [realAuxiliaryOperator_iff_whittaker μ dt (c * a) (k * t) hr₂ a t hr
    (realChi_isChi d) (realChi_isChi d) hu hu 1 1, realLambda_scale d]
  exact auxiliaryWhittaker_scale_iff (realChi_isChi d) hr 1 (localStatement.2.1 d).1 hu _ t
    ((realLambda_sq a).trans (weight_neg_one d).symm) (realChi_isChi d) 1 hr₂ c k

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance operatorTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance operatorValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance operatorLocal (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance operatorCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance operatorProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {d : F.Carrier} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
  (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ) {u : F.Carrierˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)

/-- Compare the underlying functions of transfers with possibly different twists. -/
def padicAuxiliaryOperator : SchwartzBruhat (SL(2, F.Carrier)) →ₗ[ℂ] ((Extension d)ˣ → ℂ) :=
  (auxiliarySpace (auxiliaryTwist hr).toMonoidHom).subtype.comp
    ((auxiliaryTests (auxiliaryTwist hr).toMonoidHom).subtype.comp
      (padicWeilAuxiliaryTransfer μ dt ψ t hr))

variable (ψ' : NontrivialAdditiveCharacter F) (t' : F.Carrierˣ) {u' : F.Carrierˣ} {r' : Relative d u' → ℂˣ × ℂˣ}
  (hr' : IsAuxiliaryCocycle (parity d u').ker (parity_index d u') r')

private theorem padicAuxiliaryOperator_of_scaled
    (he : scaledAuxiliaryTwist hr t (padicLambda d ψ) = scaledAuxiliaryTwist hr' t' (padicLambda d ψ')) :
    padicAuxiliaryOperator μ dt ψ t hr = padicAuxiliaryOperator μ dt ψ' t' hr' := by
  obtain ⟨hc,hη⟩ := (scaledAuxiliaryTwist_eq_iff hr t _ hr' t' _ (padicLambda_sq d ψ)).mp he
  have hn := auxiliaryNormalization_ne_zero (padicLambda_sq d ψ) t
  apply LinearMap.ext
  intro f
  funext y
  have h := padicTransfer_cross_mul μ dt ψ t ψ' t' f (hilbertMap d y)
  rw [← hc] at h
  change padicTransfer d ψ μ dt t f (hilbertMap d y) * (auxiliaryTwist hr y : ℂ) =
    padicTransfer d ψ' μ dt t' f (hilbertMap d y) * (auxiliaryTwist hr' y : ℂ)
  rw [mul_left_cancel₀ hn h, auxiliaryTwist, hη]
  rfl

/-- Restricting to one prescribed family of regular stable integrals still
recovers the scaled auxiliary twists. -/
theorem padicAuxiliaryOperator_fixed_iff (f₀ : SchwartzBruhat (SL(2, F.Carrier))) :
    (∀ f, SameRegularStableIntegrals μ f f₀ →
      padicAuxiliaryOperator μ dt ψ t hr f = padicAuxiliaryOperator μ dt ψ' t' hr' f) ↔
    scaledAuxiliaryTwist hr t (padicLambda d ψ) = scaledAuxiliaryTwist hr' t' (padicLambda d ψ') := by
  constructor
  · intro h
    have hd : Pairwise fun _ _ : Unit => ¬ IsSquare (d * d) :=
      fun i j h => (h (Subsingleton.elim i j)).elim
    obtain ⟨f,hf,he⟩ := exists_padicWeilAuxiliaryTest μ (fun _ : Unit => d) (fun _ => dt) hd ψ f₀
    have h₁ := he () ψ t u r hr
    have h₂ := he () ψ' t' u' r' hr'
    exact h₁.symm.trans ((h f hf).trans h₂)
  · intro he f _
    rw [padicAuxiliaryOperator_of_scaled μ dt ψ t hr ψ' t' hr' he]

theorem padicAuxiliaryOperator_eq_iff :
    padicAuxiliaryOperator μ dt ψ t hr = padicAuxiliaryOperator μ dt ψ' t' hr' ↔
    scaledAuxiliaryTwist hr t (padicLambda d ψ) = scaledAuxiliaryTwist hr' t' (padicLambda d ψ') := by
  refine ⟨fun he => ?_, padicAuxiliaryOperator_of_scaled μ dt ψ t hr ψ' t' hr'⟩
  exact (padicAuxiliaryOperator_fixed_iff μ dt ψ t hr ψ' t' hr' 0).mp (fun f _ => by rw [he])

theorem padicAuxiliaryOperator_iff_whittaker {χ χ' : (Extension d)ˣ →ₜ* ℂˣ}
    (hχ : IsChi d χ.toMonoidHom) (hχ' : IsChi d χ'.toMonoidHom)
    (hu : u ∉ normSubgroup d) (hu' : u' ∉ normSubgroup d) (s s' : F.Carrierˣ) :
    padicAuxiliaryOperator μ dt ψ t hr = padicAuxiliaryOperator μ dt ψ' t' hr' ↔
    auxiliaryWhittaker hχ hr s (residueNormalizedAbsoluteValue F.Carrier) t (padicLambda d ψ) =
      auxiliaryWhittaker hχ' hr' s' (residueNormalizedAbsoluteValue F.Carrier) t' (padicLambda d ψ') :=
  (padicAuxiliaryOperator_eq_iff μ dt ψ t hr ψ' t' hr').trans
    (scaledAuxiliaryTwist_iff_whittaker hr t _ hr' t' _ hχ hχ' (localStatement.1 F.Carrier d).1 hu hu'
      _ s s' (padicLambda_sq d ψ) (padicLambda_sq d ψ'))

/-- Joint change of the additive character, pinning and embedding. -/
theorem padicAuxiliaryOperator_scale_iff (hu : u ∉ normSubgroup d)
    {r₂ : Relative d u → ℂˣ × ℂˣ}
    (hr₂ : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r₂) (c k : F.Carrierˣ) :
    padicAuxiliaryOperator μ dt (ψ.scale c) (k * t) hr₂ = padicAuxiliaryOperator μ dt ψ t hr ↔
    k / c ∈ normSubgroup d ∧
      ∃ p : ℂˣ × ℂˣ, ∀ g : endoscopicGroup (parity d u).ker (parity_index d u),
        auxiliaryEmbedding _ _ hr₂ (parity_open d u) g = SemidirectProduct.inl p *
          auxiliaryEmbedding _ _ hr (parity_open d u) g * (SemidirectProduct.inl p)⁻¹ := by
  rw [padicAuxiliaryOperator_iff_whittaker μ dt (ψ.scale c) (k * t) hr₂ ψ t hr
    (padicChi_isChi d) (padicChi_isChi d) hu hu 1 1, padicLambda_scale d]
  exact auxiliaryWhittaker_scale_iff (padicChi_isChi d) hr 1 (localStatement.1 F.Carrier d).1 hu _ t
    (padicLambda_sq d ψ) (padicChi_isChi d) 1 hr₂ c k

end Padic

end Langlands.Endoscopy.Cover.EndoscopicSL2
