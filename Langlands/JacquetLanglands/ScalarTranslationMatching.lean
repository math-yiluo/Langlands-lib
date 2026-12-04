import Langlands.JacquetLanglands.DivisionCentralizerHaarTransport
import Langlands.JacquetLanglands.TransportedEllipticCharacter
import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.BaseChange.RegularSemisimpleOrbit

/-! # Translation and linear combinations of matching cusp forms and division tests -/

noncomputable section

set_option maxHeartbeats 1400000
set_option Elab.async false

namespace Langlands.JacquetLanglands

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis _root_.Topology
open Langlands.BaseChange Langlands.TraceFormula Langlands.QuotientIntegration
open Hecke.TestFunction (leftTranslate leftTranslate_apply)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Center

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

omit [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
private theorem conj_center_mul (z : Subgroup.center H) (g t : H) :
    t⁻¹ * (z.val * g) * t = z.val * (t⁻¹ * g * t) := by
  rw [← mul_assoc t⁻¹, (Subgroup.mem_center_iff.mp z.property t⁻¹), mul_assoc z.val,
    mul_assoc z.val]

omit [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
private theorem centralizer_center_mul (z : Subgroup.center H) (g : H) :
    twistedCentralizer (MonoidHom.id H) (z.val * g) = twistedCentralizer (MonoidHom.id H) g := by
  ext t
  simp only [mem_twistedCentralizer, MonoidHom.id_apply, conj_center_mul, mul_right_inj]

private def centerMulCentralizerEquiv (z : Subgroup.center H) (g : H) :
    twistedCentralizer (MonoidHom.id H) g ≃ₜ* twistedCentralizer (MonoidHom.id H) (z.val * g) :=
  subgroupContinuousMulEquiv (ContinuousMulEquiv.refl H) _ _ fun t => by
    change t ∈ twistedCentralizer (MonoidHom.id H) (z.val * g) ↔
      t ∈ twistedCentralizer (MonoidHom.id H) g
    rw [centralizer_center_mul z g]

private def centerMulQuotientEquiv (z : Subgroup.center H) (g : H) :
    LeftQuotient (twistedCentralizer (MonoidHom.id H) g) ≃ₜ
      LeftQuotient (twistedCentralizer (MonoidHom.id H) (z.val * g)) :=
  Homeomorph.Quotient.congr (Homeomorph.refl H) fun t s => by
    simp only [QuotientGroup.rightRel_apply, Homeomorph.refl_apply, id_eq, centralizer_center_mul z g]

private theorem compatible_center_mul (z : Subgroup.center H) (g : H) (μ : Measure H)
    (ξ : Measure (twistedCentralizer (MonoidHom.id H) g)) [ξ.IsMulRightInvariant]
    (σ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) g)))
    (hσ : IsCompatible (twistedCentralizer (MonoidHom.id H) g) μ ξ σ) :
    letI := isMulRightInvariant_map (centerMulCentralizerEquiv z g) ξ
    IsCompatible (twistedCentralizer (MonoidHom.id H) (z.val * g)) μ
      (Measure.map (centerMulCentralizerEquiv z g) ξ) (Measure.map (centerMulQuotientEquiv z g) σ) := by
  have h := isCompatible_map_equiv (ContinuousMulEquiv.refl H) _ _
    (centerMulCentralizerEquiv z g) (fun _ => rfl) (centerMulQuotientEquiv z g) (fun _ => rfl) μ ξ σ hσ
  have href : (⇑(ContinuousMulEquiv.refl H) : H → H) = id := rfl
  simpa only [href, Measure.map_id] using h

omit [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] in
private theorem orbitalIntegral_center_mul (z : Subgroup.center H) (g : H)
    (σ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) g))) (f : H → ℂ) :
    orbitalIntegral (z.val * g) (Measure.map (centerMulQuotientEquiv z g) σ) f =
      orbitalIntegral g σ (fun y => f (z.val * y)) := by
  let e := (centerMulQuotientEquiv z g).toMeasurableEquiv
  change (∫ q, twistedOrbitFunction (MonoidHom.id H) (z.val * g) f q ∂Measure.map e σ) =
    ∫ q, twistedOrbitFunction (MonoidHom.id H) g (fun y => f (z.val * y)) q ∂σ
  rw [integral_map_equiv e]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h t =>
    change f (t⁻¹ * (z.val * g) * t) = f (z.val * (t⁻¹ * g * t))
    rw [conj_center_mul]

end Center

universe u

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [IsTopologicalRing D] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
local instance : MeasurableSpace Dˣ := borel Dˣ
local instance : BorelSpace Dˣ := ⟨rfl⟩

/-- Scalar translating a matching pair with split constant terms zero gives another
matching pair. Both translations use the image of the same element of the base field. -/
theorem AreMatching.scalarTranslate (hn : 0 < n) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure Dˣ)
    {f : SchwartzBruhat G} {f' : SchwartzBruhat Dˣ} (hc : HasVanishingConstantTerms (f : G → ℂ))
    (hm : AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ)) (a : Fˣ) :
    AreMatching μ ν (leftTranslate (GeneralLinear.scalar a) f : G → ℂ)
      (leftTranslate (Units.map (algebraMap F D) a) f' : Dˣ → ℂ) := by
  let fa := leftTranslate (GeneralLinear.scalar a) f
  let f'a := leftTranslate (Units.map (algebraMap F D) a) f'
  refine ⟨cuspFormOrbitalVanishing F n hn μ fa (hc.comp_mul_left _), ?_⟩
  intro g x h ξ _ _ ζ _ _ σ ω hσ hω hξζ
  let zG := GeneralLinear.scalarToCenter (n := n) a⁻¹
  let zD := divisionScalarCenter F D a⁻¹
  let eG := centerMulCentralizerEquiv zG g
  let eD := centerMulCentralizerEquiv zD x
  let ξa := Measure.map eG ξ
  let ζa := Measure.map eD ζ
  let σa := Measure.map (centerMulQuotientEquiv zG g) σ
  let ωa := Measure.map (centerMulQuotientEquiv zD x) ω
  let : ξa.IsHaarMeasure := eG.isHaarMeasure_map ξ
  let : ζa.IsHaarMeasure := eD.isHaarMeasure_map ζ
  let : ξa.IsMulRightInvariant := isMulRightInvariant_map eG ξ
  let : ζa.IsMulRightInvariant := isMulRightInvariant_map eD ζ
  let e := (eG.symm.trans h.centralizerEquiv).trans eD
  have he : Measure.map e ξa = ζa := by
    have hm₀ := h.map_centralizerEquiv_of_associated ξ ζ hξζ
    have heMeas : Measurable (⇑e) := e.continuous.measurable
    have hGMeas : Measurable (⇑eG) := eG.continuous.measurable
    have hDMeas : Measurable (⇑eD) := eD.continuous.measurable
    have hCMeas : Measurable (⇑h.centralizerEquiv) := h.centralizerEquiv.continuous.measurable
    change Measure.map e (Measure.map eG ξ) = Measure.map eD ζ
    rw [Measure.map_map heMeas hGMeas, ← hm₀, Measure.map_map hDMeas hCMeas]
    congr 1
  have hs : ((e ⟨zG.val * g, self_mem_glCentralizer _⟩ : divisionCentralizer (zD.val * x)) : Dˣ) =
      zD.val * x := by
    let zg : glCentralizer g := ⟨zG, center_le_centralizer g zG.property⟩
    let gg : glCentralizer g := ⟨g, self_mem_glCentralizer g⟩
    have hz : (h.centralizerEquiv zg).val = zD.val := h.centralizerEquiv_apply_scalar a⁻¹
    have he₀ : eG.symm ⟨zG.val * g, self_mem_glCentralizer _⟩ = zg * gg := Subtype.ext rfl
    change (h.centralizerEquiv (eG.symm ⟨_, self_mem_glCentralizer _⟩)).val = _
    rw [he₀, map_mul, Subgroup.coe_mul, hz, h.centralizerEquiv_apply_self]
  have ha : Corresponds F D (zG.val * g) (zD.val * x) := h.scalar_mul a⁻¹
  have hma := hm.2 _ _ ha ξa ζa σa ωa (compatible_center_mul zG g μ ξ σ hσ)
    (compatible_center_mul zD x ν ζ ω hω) ⟨e, hs, he⟩
  rw [orbitalIntegral_center_mul zG g σ, orbitalIntegral_center_mul zD x ω] at hma
  have hfa : (fa : G → ℂ) = fun t => f (zG.val * t) := by
    funext t
    rw [leftTranslate_apply, ← map_inv (GeneralLinear.scalar (n := n))]
    rfl
  have hf'a : (f'a : Dˣ → ℂ) = fun t => f' (zD.val * t) := by
    funext t
    exact congrArg (fun s : Dˣ => f' (s * t))
      (map_inv (Units.map (algebraMap F D).toMonoidHom) a).symm
  exact hfa.symm ▸ hf'a.symm ▸ hma

section Linear

private theorem orbitalIntegral_sub_smul {H : Type*} [Group H] (g : H) [TopologicalSpace H]
    (σ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) g))) (f g' : H → ℂ)
    (c : ℂ) (hf : Integrable (twistedOrbitFunction (MonoidHom.id H) g f) σ)
    (hg : Integrable (twistedOrbitFunction (MonoidHom.id H) g g') σ) :
    orbitalIntegral g σ (fun t => f t - c * g' t) =
      orbitalIntegral g σ f - c * orbitalIntegral g σ g' := by
  have he : twistedOrbitFunction (MonoidHom.id H) g (fun t => f t - c * g' t) =
      fun q => twistedOrbitFunction (MonoidHom.id H) g f q -
        c * twistedOrbitFunction (MonoidHom.id H) g g' q := by
    funext q
    induction q using Quotient.inductionOn with
    | h t => rfl
  simp only [orbitalIntegral, twistedOrbitalIntegral, he]
  rw [integral_sub hf (hg.const_mul c), integral_const_mul]

/-- A difference with a scalar multiple preserves matching when the split inputs
have vanishing constant terms. -/
theorem AreMatching.sub_smul (hn : 0 < n) (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure Dˣ)
    {f g : SchwartzBruhat G} {f' g' : SchwartzBruhat Dˣ}
    (hf : HasVanishingConstantTerms (f : G → ℂ)) (hg : HasVanishingConstantTerms (g : G → ℂ))
    (hmf : AreMatching μ ν (f : G → ℂ) (f' : Dˣ → ℂ))
    (hmg : AreMatching μ ν (g : G → ℂ) (g' : Dˣ → ℂ)) (c : ℂ) :
    AreMatching μ ν ((f - c • g : SchwartzBruhat G) : G → ℂ)
      ((f' - c • g' : SchwartzBruhat Dˣ) : Dˣ → ℂ) := by
  refine ⟨cuspFormOrbitalVanishing F n hn μ (f - c • g) (hf.sub (hg.const_mul c)), ?_⟩
  intro y x h ξ _ _ ζ _ _ σ ω hσ hω hξζ
  let : σ.Regular := hσ.regular
  let : ω.Regular := hω.regular
  have hGL (b : SchwartzBruhat G) :
      Integrable (twistedOrbitFunction (MonoidHom.id G) y b) σ := by
    have hco := hasCompactSupport_regularSemisimpleOrbitFunction y h.1.1 b.hasCompactSupport
    have hc : Continuous (twistedOrbitFunction (MonoidHom.id G) y (b : G → ℂ)) := by
      rw [regularSemisimpleOrbitFunction_eq_comp y h.1.1]
      exact b.continuous.comp (continuous_subtype_val.comp
        (regularSemisimpleOrbitHomeomorph y h.1.1).continuous)
    exact hc.integrable_of_hasCompactSupport hco
  have hD (b : SchwartzBruhat Dˣ) :
      Integrable (twistedOrbitFunction (MonoidHom.id Dˣ) x b) ω := by
    let : CompactSpace (LeftQuotient (divisionCentralizer x)) :=
      compactSpace_leftQuotient_divisionUnits F D _ (center_le_centralizer x)
    have hc : Continuous (twistedOrbitFunction (MonoidHom.id Dˣ) x (b : Dˣ → ℂ)) :=
      continuous_quot_lift _ (b.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change orbitalIntegral y σ (fun t => f t - c * g t) =
    orbitalIntegral x ω (fun t => f' t - c * g' t)
  rw [orbitalIntegral_sub_smul y σ _ _ c (hGL f) (hGL g),
    orbitalIntegral_sub_smul x ω _ _ c (hD f') (hD g'),
    hmf.2 y x h ξ ζ σ ω hσ hω hξζ, hmg.2 y x h ξ ζ σ ω hσ hω hξζ]

end Linear

end Langlands.JacquetLanglands
