import Langlands.Endoscopy.EllipticSL2.RealSeries
import Langlands.Endoscopy.EllipticSL2.CharacterOrbits
import Langlands.Endoscopy.EllipticSL2.RealInversion

/-! # Character integrals of real elliptic transfer -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (a : ℝˣ)
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (t : ℝˣ)

/-- The linear family of integrals of the transfer against continuous torus characters. -/
def realSpectralTransfer : groupTests →ₗ[ℂ] ((Torus d →ₜ* ℂˣ) → ℂ) where
  toFun f := characterIntegral dt (realTransfer a μ dt t f).val
  map_add' f g := by
    funext θ
    have hi (u : torusTests d) : Integrable (fun z => u.val z * (θ z : ℂ)) dt :=
      ((test_continuous (coords_continuous d) u).mul
        (Units.continuous_val.comp θ.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [map_add]
    simp only [characterIntegral, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hi _) (hi _)
  map_smul' r f := by
    funext θ
    rw [map_smul]
    simp only [characterIntegral, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul, RingHom.id_apply]

variable (c : (Torus d →ₜ* ℂˣ) → ℂ) (f f₀ : groupTests)

theorem realSpectralTransfer_rapid : RapidRealCoefficients (realSpectralTransfer a μ dt t f) :=
  rapidRealCoefficients_characterIntegral dt (realTransfer a μ dt t f)

theorem realSpectralTransfer_inv (θ : Torus d →ₜ* ℂˣ) :
    realSpectralTransfer a μ dt t f θ⁻¹ = realSpectralTransfer a μ dt t f θ :=
  characterIntegral_inv dt (realTransfer_inv a μ dt t f) θ

theorem realSpectralTransfer_scale (s : ℝˣ) :
    realSpectralTransfer (s * a) μ dt t = normWeight d (s : ℝ) • realSpectralTransfer a μ dt t := by
  ext f θ : 2
  change characterIntegral dt (realTransfer (s * a) μ dt t f).val θ =
    normWeight d (s : ℝ) * characterIntegral dt (realTransfer a μ dt t f).val θ
  rw [realTransfer_scale]
  simp only [LinearMap.smul_apply, characterIntegral, Submodule.coe_smul_of_tower, Pi.smul_apply,
    smul_eq_mul, mul_assoc, integral_const_mul]

theorem realSpectralTransfer_scale_eq (s : ℝˣ) :
    realSpectralTransfer (s * a) μ dt t = realSpectralTransfer a μ dt (s * t) := by
  apply LinearMap.ext
  intro g
  change characterIntegral dt (realTransfer (s * a) μ dt t g).val =
    characterIntegral dt (realTransfer a μ dt (s * t) g).val
  rw [realTransfer_scale_eq]

theorem realCharacterSeries_realSpectralTransfer :
    realCharacterSeries dt (realSpectralTransfer a μ dt t f) = (realTransfer a μ dt t f).val :=
  realCharacterSeries_characterIntegral dt
    (test_continuous (coords_continuous d) (realTransfer a μ dt t f))
    (realSpectralTransfer_rapid a μ dt t f)

theorem realSpectralTransfer_eq_iff_prescribesRealOrbits (hc : RapidRealCoefficients c)
    (hf : SameRealRegularIntegrals μ f f₀) :
    realSpectralTransfer a μ dt t f = c ↔
      PrescribesRealOrbits a μ dt t f f₀ ⟨_, realCharacterSeries_mem_torusTests dt c hc⟩ := by
  rw [prescribesRealOrbits_iff a μ dt t f f₀ _ hf, allRealTransfers_iff]
  constructor
  · intro he
    apply Subtype.ext
    exact (congrArg (realCharacterSeries dt) he.symm).trans
      (realCharacterSeries_realSpectralTransfer a μ dt t f)
  · intro he
    change characterIntegral dt (realTransfer a μ dt t f).val = c
    rw [← he]
    exact characterIntegral_realCharacterSeries dt c hc

theorem exists_realSpectralTransfer_fixed_regular_iff :
    (∃ g, SameRealRegularIntegrals μ g f₀ ∧ realSpectralTransfer a μ dt t g = c) ↔
      RapidRealCoefficients c ∧ ∀ θ, c θ⁻¹ = c θ := by
  constructor
  · rintro ⟨g, _, rfl⟩
    exact ⟨realSpectralTransfer_rapid a μ dt t g, realSpectralTransfer_inv a μ dt t g⟩
  · rintro ⟨hc,he⟩
    obtain ⟨g,hg,hp⟩ := (exists_prescribesRealOrbits_iff a μ dt t f₀
      ⟨_,realCharacterSeries_mem_torusTests dt c hc⟩).mpr (realCharacterSeries_inv dt c he)
    exact ⟨g,hg,(realSpectralTransfer_eq_iff_prescribesRealOrbits a μ dt t c g f₀ hc hg).mpr hp⟩

/-- Simultaneous image on the root cover and all continuous auxiliary data. -/
theorem exists_realTransfer_characterIntegrals_iff_rapid :
    (∃ g, SameRealRegularIntegrals μ g f₀ ∧
      HasCharacterIntegrals (localStatement.2.1 d).1 dt (realGenuineTransfer a μ dt t g).val
        (fun ρ => (realAuxiliaryTransfer a μ dt t (auxiliaryCharacter_smooth ρ) g).val) c) ↔
      RapidRealCoefficients c ∧ ∀ θ, c θ⁻¹ = c θ := by
  simp_rw [realTransfer_hasCharacterIntegrals_iff]
  exact exists_realSpectralTransfer_fixed_regular_iff a μ dt t c f₀

/-- For independently specified continuous tests, the common coefficients must also agree. -/
theorem exists_realTransfersComparisonFamily_iff {u : ℝˣ} (hu : u ∉ normSubgroup d)
    {m : RegularMeasures d u} (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))
    {φ : genuineSpace d} {A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom}
    (hφ : Continuous φ.val) (hA : ∀ ρ, Continuous (A ρ).val) :
    (∃ g : groupTests, SameRealRegularIntegrals μ g f₀ ∧
      TransfersComparisonFamily g.val AbsoluteValue.abs (realLambda a) t m φ A) ↔
    ∃ b, HasCharacterIntegrals (localStatement.2.1 d).1 dt φ A b ∧
      RapidRealCoefficients b ∧ ∀ θ, b θ⁻¹ = b θ := by
  simp_rw [fun g => realTransfersComparisonFamily_iff a μ dt t hu h g hφ hA]
  constructor
  · rintro ⟨g, _, hg⟩
    exact ⟨realSpectralTransfer a μ dt t g, hg, realSpectralTransfer_rapid a μ dt t g,
      realSpectralTransfer_inv a μ dt t g⟩
  · rintro ⟨b,hb,hr,he⟩
    obtain ⟨g,hg,rfl⟩ := (exists_realSpectralTransfer_fixed_regular_iff a μ dt t b f₀).mpr ⟨hr,he⟩
    exact ⟨g,hg,hb⟩

end Langlands.Endoscopy.EllipticSL2
