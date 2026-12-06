import Langlands.BaseChange.CyclicInductionSplitFactor
import Langlands.BaseChange.CyclicInductionInducedLiftSupport
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.BaseChange.WeightedOrbitalEquiv

/-! # Split cyclic induction from ordinary parabolic orbital descent -/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands QuotientIntegration TraceFormula WeightedOrbitalEquiv

universe u v

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [CommRing E] [TopologicalSpace E] [Algebra F E]
  {m d : ℕ} (hm : 0 < m) (e : E ≃ₐ[F] (Fin d → F))

local notation "B" => cyclicInductionSplitBlockShape m d hm
local notation "G" => GeneralLinear (m * d) F
local notation "M" => BlockShape.Levi (cyclicInductionSplitBlockShape m d hm) F
local notation "H" => GeneralLinear m E
local notation "C[" x "]" => twistedCentralizer (MonoidHom.id _) x

/-- The split coordinates identify the upper matrix group and the Levi as topological
groups when the algebra coordinates are bicontinuous. -/
def cyclicInductionSplitLeviContinuousEquiv (he : Continuous e) (hi : Continuous e.symm) :
    H ≃ₜ* M :=
  let eMatrix : Matrix (Fin m) (Fin m) E ≃ₜ* Matrix (Fin m) (Fin m) (Fin d → F) :=
    { toMulEquiv := e.toRingEquiv.mapMatrix.toMulEquiv
      continuous_toFun := continuous_id.matrix_map he
      continuous_invFun := continuous_id.matrix_map hi }
  let ePi : Matrix (Fin m) (Fin m) (Fin d → F) ≃ₜ*
      (Fin d → Matrix (Fin m) (Fin m) F) :=
    { toMulEquiv := Matrix.piRingEquiv.toMulEquiv
      continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
        continuous_pi fun k => (continuous_apply i).comp
          ((continuous_apply k).comp (continuous_apply j))
      continuous_invFun := continuous_pi fun j => continuous_pi fun k =>
        continuous_pi fun i => (continuous_apply k).comp
          ((continuous_apply j).comp (continuous_apply i)) }
  (Units.mapContinuousMulEquiv (eMatrix.trans ePi)).trans ContinuousMulEquiv.piUnits

@[simp]
theorem cyclicInductionSplitLeviContinuousEquiv_apply (he : Continuous e)
    (hi : Continuous e.symm) (g : H) :
    cyclicInductionSplitLeviContinuousEquiv hm e he hi g = cyclicInductionSplitLeviEquiv hm e g := by
  funext i
  apply Units.ext
  rfl

variable [IsTopologicalRing F] [IsTopologicalRing E]
  [MeasurableSpace (GeneralLinear (m * d) F)]
  [BorelSpace (GeneralLinear (m * d) F)] [MeasurableSpace (GeneralLinear m E)]
  [BorelSpace (GeneralLinear m E)]
  [MeasurableSpace (BlockShape.Levi (cyclicInductionSplitBlockShape m d hm) F)]
  [BorelSpace (BlockShape.Levi (cyclicInductionSplitBlockShape m d hm) F)]

/-- At a split place with trivial weight, a pair with the ordinary block-Levi descent
identity has matching cyclic induction orbital integrals. -/
def CyclicInductionSplitOrbitalDescentStatement (he : Continuous e) (hi : Continuous e.symm)
    (σ : E ≃ₐ[F] E) (b : Module.Basis (Fin d) F E) (e₀ : E)
    (aF : F →* ℝ) (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H)
    (φ : G → ℂ) (ψ : M → ℂ) : Prop :=
  IsCyclicAlgebra σ d →
  (∀ z, e (σ z) = splitCyclicShift F d (e z)) →
  IsUnit e₀ → σ e₀ = (-1) ^ (m * (d - 1)) * e₀ → (∀ t, 0 ≤ aF t) →
  let eH := cyclicInductionSplitLeviContinuousEquiv hm e he hi
  (∀ (z : M), IsRegularSemisimple ((B).leviEmbedding F z) →
    ∀ (μA : Measure C[z]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
      (μZ : Measure (glCentralizer ((B).leviEmbedding F z)))
      [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant]
      (νA : Measure (LeftQuotient C[z]))
      (νZ : Measure (LeftQuotient (glCentralizer ((B).leviEmbedding F z)))),
    IsCompatible _ (μH.map eH) μA νA → IsCompatible _ μG μZ νZ →
    μA.map (fun x : C[z] => (B).leviEmbedding F x.val) = μZ.map Subtype.val →
    (Real.sqrt (aF (relativeParabolicDiscriminant (B) F z)) : ℂ) *
        orbitalIntegral ((B).leviEmbedding F z) νZ φ = orbitalIntegral z νA ψ) →
  AreWeightedTransferMatching (algebraRestrictionEmbedding b m) 1
    (algebraInductionTransferFactor aF b 1 σ e₀) μG μH φ (ψ ∘ eH)

set_option maxHeartbeats 1500000 in
theorem cyclicInductionSplitOrbitalDescent (he : Continuous e) (hi : Continuous e.symm)
    (σ : E ≃ₐ[F] E) (b : Module.Basis (Fin d) F E) (e₀ : E)
    (aF : F →* ℝ) (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H)
    (φ : G → ℂ) (ψ : M → ℂ) :
    CyclicInductionSplitOrbitalDescentStatement hm e he hi σ b e₀ aF μG μH φ ψ := by
  classical
  intro hσ hShift hUnit hEig hAbs eH hDesc γ hγ μTH _ _ μTG _ _ νH νG hνH hνG hCentralizers
  let z := eH γ
  let ι := algebraRestrictionEmbedding b m
  let δ := ι γ
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_splitLevi hm e b
  have hxz : ∀ t : H, x⁻¹ * ι t * x = (B).leviEmbedding F (eH t) := by
    intro t
    rw [show ι t = algebraRestrictionEmbedding b m t from rfl, hx t]
    simp only [cyclicInductionSplitLeviContinuousEquiv_apply, eH]
    group
  let g := twistedConj (MonoidHom.id G) x δ
  have hg : g = (B).leviEmbedding F z := hxz γ
  have hReg : IsRegularSemisimple g := isRegularSemisimple_conj hγ x
  let eTH := centralizerEquiv eH γ
  let eTG := twistedCentralizerConj (MonoidHom.id G) δ x
  let μA := μTH.map eTH
  let μZ := μTG.map eTG
  let νA := νH.map (quotientEquiv eH γ)
  let νZ := νG.map (twistedOrbitQuotientConj (MonoidHom.id G) δ x)
  let : μA.IsHaarMeasure := eTH.isHaarMeasure_map μTH
  let : μZ.IsHaarMeasure := eTG.isHaarMeasure_map μTG
  let : μA.IsMulRightInvariant := isMulRightInvariant_map eTH μTH
  let : μZ.IsMulRightInvariant := isMulRightInvariant_map eTG μTG
  have hνA : IsCompatible C[z] (μH.map eH) μA νA :=
    isCompatible_map eH γ μH μTH νH hνH
  have hνZ : IsCompatible C[g] μG μZ νZ :=
    isCompatible_map_twistedConj _ _ _ μTG μZ μG rfl νG hνG
  have hμ : μA.map (fun t : C[z] => (B).leviEmbedding F t.val) = μZ.map Subtype.val := by
    let c : G → G := fun t => x⁻¹ * t * x
    have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
    have hι : Measurable fun t : C[γ] => ι t.val := by
      have hιc : Continuous ι := by
        have h : (⇑ι : H → G) = fun t => x * (B).leviEmbedding F (eH t) * x⁻¹ := by
          funext t
          rw [hx t]
          rfl
        rw [h]
        exact (continuous_const.mul (((B).leviEmbeddingContinuous F).continuous.comp
          eH.continuous)).mul continuous_const
      exact hιc.measurable.comp measurable_subtype_coe
    have hDiff := congrArg (Measure.map c) hCentralizers
    rw [Measure.map_map hc.measurable hι, Measure.map_map hc.measurable measurable_subtype_coe]
      at hDiff
    have hEmb : Measurable (fun t : C[z] => (B).leviEmbedding F t.val) :=
      ((B).leviEmbeddingContinuous F).continuous.measurable.comp measurable_subtype_coe
    have hLeft : μA.map (fun t : C[z] => (B).leviEmbedding F t.val) =
        μTH.map ((fun t : C[z] => (B).leviEmbedding F t.val) ∘ eTH) :=
      Measure.map_map hEmb eTH.continuous.measurable
    have hRight : μZ.map Subtype.val = μTG.map (Subtype.val ∘ eTG) :=
      Measure.map_map measurable_subtype_coe eTG.continuous.measurable
    rw [hLeft, hRight]
    simpa only [eTH, centralizerEquiv, twistedCentralizerEquiv_apply_coe, eTG,
      twistedCentralizerConj_apply_coe, Function.comp_def, c, hxz] using hDiff
  have hAt (y : G) (hy : y = (B).leviEmbedding F z) (hRy : IsRegularSemisimple y)
      (η : Measure C[y]) [η.IsHaarMeasure] [η.IsMulRightInvariant]
      (ξ : Measure (LeftQuotient C[y])) (hξ : IsCompatible C[y] μG η ξ)
      (hη : μA.map (fun t : C[z] => (B).leviEmbedding F t.val) = η.map Subtype.val) :
      (Real.sqrt (aF (relativeParabolicDiscriminant (B) F z)) : ℂ) * orbitalIntegral y ξ φ =
        orbitalIntegral z νA ψ := by
    subst y
    exact hDesc z hRy μA η νA ξ hνA hξ hη
  have hEq := hAt g hg hReg μZ νZ hνZ hμ
  have hGO : orbitalIntegral g νZ φ = orbitalIntegral δ νG φ :=
    (twistedOrbitalIntegral_map_conj (MonoidHom.id G) δ x νG φ).2
  have hHO : orbitalIntegral z νA ψ = orbitalIntegral γ νH (ψ ∘ eH) :=
    (integrable_and_twistedOrbitalIntegral_map_equiv eH (MonoidHom.id H) (MonoidHom.id M)
      (fun _ => rfl) γ νH ψ).2
  have hFactor := algebraInductionTransferFactor_splitLevi_of_trivial hm hσ b e hShift e₀
    hUnit hEig aF hAbs 1 (fun _ => rfl) γ hγ
  rw [hGO, hHO] at hEq
  have hTriv : ∀ t ∈ glCentralizer (algebraRestrictionEmbedding b m γ),
      (1 : G →* Circle) t = 1 := fun _ _ => rfl
  rw [dite_eq_left hTriv, weightedOrbitalIntegral_eq_orbitalIntegral 1 (fun _ => rfl), hFactor]
  simpa only [δ, z, eH, ι, cyclicInductionSplitLeviContinuousEquiv_apply] using hEq

end Langlands.BaseChange
