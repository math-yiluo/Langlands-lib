import Langlands.Endoscopy.EllipticSL2.CentralImage
import Langlands.Endoscopy.EllipticSL2.TraceCharacterImage

/-! # Central signs and the spectral image of elliptic SL₂ transfer -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

section Involution

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dt : Measure G) [dt.IsHaarMeasure]

/-- Translating by an element of order dividing two multiplies the trace by its character. -/
theorem characterIntegral_involution {a : G} (ha : a ^ 2 = 1) (g : G → ℂ) (θ : G →ₜ* ℂˣ) :
    characterIntegral dt (fun z => g (a * z)) θ = (θ a : ℂ) * characterIntegral dt g θ := by
  unfold characterIntegral
  rw [← integral_mul_left_eq_self (μ := dt) (fun z => g (a * z) * (θ z : ℂ)) a,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← mul_assoc a a z, ← sq a, ha, one_mul, map_mul, Units.val_mul, mul_left_comm]

variable [T2Space G] [CompactSpace G]

/-- On a compact group with separating characters the support detects the sign. -/
theorem translation_eq_iff_character_support (hs : CharactersSeparate G) {a : G} (ha : a ^ 2 = 1)
    {g : G → ℂ} (hg : Continuous g) (α : ℂ) :
    (∀ z, g (a * z) = α * g z) ↔
      ∀ θ ∈ Function.support (characterIntegral dt g), (θ a : ℂ) = α := by
  have hc (θ : G →ₜ* ℂˣ) : characterIntegral dt (fun z => α * g z) θ =
      α * characterIntegral dt g θ := by
    simp only [characterIntegral, mul_assoc, integral_const_mul]
  constructor
  · intro h θ hθ
    have he := characterIntegral_involution dt ha g θ
    rw [funext h, hc] at he
    exact mul_right_cancel₀ (Function.mem_support.mp hθ) he.symm
  · intro h
    have he : (fun z => g (a * z)) = (fun z => α * g z) := by
      apply eq_of_characterIntegral_eq dt hs (hg.comp (continuous_const.mul continuous_id))
        (continuous_const.mul hg)
      funext θ
      refine (characterIntegral_involution dt ha g θ).trans (Eq.trans ?_ (hc θ).symm)
      by_cases hθ : characterIntegral dt g θ = 0
      · rw [hθ, mul_zero, mul_zero]
      · rw [h θ (Function.mem_support.mpr hθ)]
    exact congrFun he

end Involution

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

/-- Support condition for the character integrals of a transfer from sign `ε`. -/
def CentralSupport {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)]
    (ε : ℂ) (c : (Torus d →ₜ* ℂˣ) → ℂ) : Prop :=
  ∀ θ ∈ Function.support c, (θ (torusMinusOne d) : ℂ) = normWeight d (-1) * ε

theorem hasTransferSign_iff_centralSupport {F : Type} [NontriviallyNormedField F]
    [ProperSpace F] {d : F} [Fact (¬ IsSquare d)] [MeasurableSpace (Torus d)] [BorelSpace (Torus d)]
    (dt : Measure (Torus d)) [dt.IsHaarMeasure] (hs : CharactersSeparate (Torus d))
    {g : Torus d → ℂ} (hg : Continuous g) (ε : ℂ) :
    HasTransferSign ε g ↔ CentralSupport ε (characterIntegral dt g) :=
  translation_eq_iff_character_support dt hs (torusMinusOne_sq d) hg _

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

variable {ε : ℂ} (hε : ε ^ 2 = 1) (f₀ : groupTests) (h₀ : HasCentralSign ε f₀.val)
  (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ)

include hε h₀ in
theorem exists_realTransfers_central_coefficients_iff :
    (∃ f : groupTests, HasCentralSign ε f.val ∧ SameRealRegularIntegrals μ f f₀ ∧ ∀ i,
      characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) f).val = c i) ↔
    RealTransferCoefficients d a t c ∧ ∀ i, CentralSupport ε (c i) := by
  have h := exists_realTransfers_coefficients_iff μ d dt a t f₀ c
  have aux (w : groupTests) (he : ∀ i, characterIntegral (dt i) (realTransfer (a i) μ (dt i) (t i) w).val = c i) :
      (∀ i, HasTransferSign ε (realTransfer (a i) μ (dt i) (t i) w).val) ↔ ∀ i, CentralSupport ε (c i) := by
    let g : ∀ i, torusTests (d i) := fun i => realTransfer (a i) μ (dt i) (t i) w
    apply forall_congr'
    intro i
    rw [← he i]
    exact hasTransferSign_iff_centralSupport (dt i) (charactersSeparate_realTorus (d i))
      (test_continuous (coords_continuous (d i)) (g i)) ε
  constructor
  · rintro ⟨f,hf,hs,he⟩
    refine ⟨h.mp ⟨f,hs,he⟩,(aux f he).mp ?_⟩
    have ht := (exists_realTransfers_central_iff μ d dt a t hε f₀ h₀
      (fun i => realTransfer (a i) μ (dt i) (t i) f)).mp ⟨f,hf,hs,fun i => (allRealTransfers_iff _ _ _ _ _ _).mpr rfl⟩
    exact ht.2
  · rintro ⟨hc,hc'⟩
    obtain ⟨w,_,he⟩ := h.mpr hc
    obtain ⟨f,hf,hs,ht⟩ := (exists_realTransfers_central_iff μ d dt a t hε f₀ h₀
      (fun i => realTransfer (a i) μ (dt i) (t i) w)).mpr
      ⟨traceCompatible_realTransfer μ d dt a t w,(aux w he).mpr hc'⟩
    simp_rw [allRealTransfers_iff] at ht
    exact ⟨f,hf,hs,fun i => by rw [← ht i, he]⟩

include hε h₀ in
theorem exists_realTransfers_central_characterIntegrals_iff :
    (∃ f : groupTests, HasCentralSign ε f.val ∧ SameRealRegularIntegrals μ f f₀ ∧ ∀ i,
      HasCharacterIntegrals (localStatement.2.1 (d i)).1 (dt i)
        (realGenuineTransfer (a i) μ (dt i) (t i) f).val
        (fun ρ => (realAuxiliaryTransfer (a i) μ (dt i) (t i) (auxiliaryCharacter_smooth ρ) f).val)
        (c i)) ↔ RealTransferCoefficients d a t c ∧
      ∀ i, CentralSupport ε (c i) := by
  simp_rw [realTransfer_hasCharacterIntegrals_iff]
  exact exists_realTransfers_central_coefficients_iff μ d dt a t hε f₀ h₀ c

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance centralCoefficientsTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance centralCoefficientsValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance centralCoefficientsLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance centralCoefficientsCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance centralCoefficientsProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

private local instance centralCoefficientsTotallyDisconnected (d : F.Carrier) : TotallyDisconnectedSpace (Torus d) := by
  refine ⟨fun S _ hS x hx y hy => ?_⟩
  have h := hS.image _ ((extensionCoordinates d).continuous.comp
    (Units.continuous_val.comp (torus_val_continuous d))).continuousOn
  exact Subtype.ext (Units.ext ((extensionCoordinates d).injective
    (h.subsingleton (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))))

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

variable {ε : ℂ} (hε : ε ^ 2 = 1) (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (h₀ : HasCentralSign ε f₀)
  (c : ∀ i, (Torus (d i) →ₜ* ℂˣ) → ℂ)

include hε h₀ in
theorem exists_padicTransfers_central_coefficients_iff :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧ SameRegularStableIntegrals μ f f₀ ∧ ∀ i,
      characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) f) = c i) ↔
    PadicTransferCoefficients d ψ t c ∧ ∀ i, CentralSupport ε (c i) := by
  have h := exists_padicTransfers_coefficients_iff μ d dt ψ t f₀ c
  have aux (w : SchwartzBruhat (SL(2, F.Carrier))) (he : ∀ i, characterIntegral (dt i) (padicTransfer (d i) (ψ i) μ (dt i) (t i) w) = c i) :
      (∀ i, HasTransferSign ε (padicTransfer (d i) (ψ i) μ (dt i) (t i) w)) ↔ ∀ i, CentralSupport ε (c i) := by
    let g : ∀ i, SchwartzBruhat (Torus (d i)) := fun i => padicTransfer (d i) (ψ i) μ (dt i) (t i) w
    apply forall_congr'
    intro i
    rw [← he i]
    exact hasTransferSign_iff_centralSupport (dt i) (charactersSeparate_nonarchimedeanTorus (d i))
      ((g i).continuous) ε
  constructor
  · rintro ⟨f,hf,hs,he⟩
    refine ⟨h.mp ⟨f,hs,he⟩,(aux f he).mp ?_⟩
    have ht := (exists_padicTransfers_central_iff μ d dt ψ t hε f₀ h₀
      (fun i => padicTransfer (d i) (ψ i) μ (dt i) (t i) f)).mp ⟨f,hf,hs,fun i => (allPadicTransfers_iff _ _ _ _ _ _).mpr rfl⟩
    exact ht.2
  · rintro ⟨hc,hc'⟩
    obtain ⟨w,_,he⟩ := h.mpr hc
    obtain ⟨f,hf,hs,ht⟩ := (exists_padicTransfers_central_iff μ d dt ψ t hε f₀ h₀
      (fun i => padicTransfer (d i) (ψ i) μ (dt i) (t i) w)).mpr
      ⟨traceCompatible_padicTransfer μ d dt ψ t w,(aux w he).mpr hc'⟩
    simp_rw [allPadicTransfers_iff] at ht
    exact ⟨f,hf,hs,fun i => by rw [← ht i, he]⟩

include hε h₀ in
theorem exists_padicTransfers_central_characterIntegrals_iff :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧ SameRegularStableIntegrals μ f f₀ ∧ ∀ i,
      HasCharacterIntegrals (localStatement.1 F.Carrier (d i)).1 (dt i)
        (padicGenuineTransfer μ (dt i) (ψ i) (t i) f).val
        (fun ρ => (padicAuxiliaryTransfer μ (dt i) (ψ i) (t i)
          (ρ := ρ.toMonoidHom) ρ.continuous f).val) (c i)) ↔ PadicTransferCoefficients d ψ t c ∧
      ∀ i, CentralSupport ε (c i) := by
  simp_rw [padicTransfer_hasCharacterIntegrals_iff]
  exact exists_padicTransfers_central_coefficients_iff μ d dt ψ t hε f₀ h₀ c

end Padic

end Langlands.Endoscopy.EllipticSL2
