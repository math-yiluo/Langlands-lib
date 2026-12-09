import Langlands.Analysis.CompactFactorizationRightTranslation
import Langlands.Representation.RealReductive.IwasawaANModularCharacter
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Inversion symmetry of the real elementary spherical function -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Inversion preserves the elementary spherical function of an inner-type group. -/
def SphericalXiInversionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → ∀ (d : R.IwasawaCoordinates) (g : G), sphericalXi d g⁻¹ = sphericalXi d g

theorem sphericalXi_inversion : R.SphericalXiInversionStatement := by
  intro hR d g
  let := R.t2Space
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let := d.isClosed_iwasawaANSubgroup.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haar
  let : μ.IsMulRightInvariant := ⟨fun x => by
    rw [map_right_mul_eq_modularCharacterFun_smul μ x]
    have h : modularCharacterFun x = 1 := R.modularCharacter_eq_one hR x
    rw [h, one_smul]⟩
  let w := d.iwasawaWeight
  let φ : G → ℝ≥0∞ := fun x => ENNReal.ofReal (w x * w (x * g))
  have hw (x : G) : 0 ≤ w x := Real.exp_nonneg _
  have hφ : Measurable φ :=
    (d.continuous_iwasawaWeight.mul (d.continuous_iwasawaWeight.comp
      (continuous_id.mul_const g))).measurable.ennreal_ofReal
  have hcov (p : d.iwasawaANSubgroup) (y : G) :
      φ ((p : G) * y) = (modularCharacter p : ℝ≥0∞) * φ y := by
    unfold φ w
    rw [mul_assoc (p : G) y g, d.iwasawaWeight_iwasawaANSubgroup_mul,
      d.iwasawaWeight_iwasawaANSubgroup_mul]
    have hfactor :
        (w (p : G) * w y) * (w (p : G) * w (y * g)) =
          w (p : G) ^ 2 * (w y * w (y * g)) := by ring
    change ENNReal.ofReal ((w (p : G) * w y) * (w (p : G) * w (y * g))) =
      (modularCharacter p : ℝ≥0∞) * ENNReal.ofReal (w y * w (y * g))
    rw [hfactor, ← d.modularCharacter_iwasawaANSubgroup p,
      ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  let K := R.maximalCompact
  let inherited : MeasurableSpace K := inferInstance
  have hInherited : @BorelSpace K _ inherited := inferInstance
  have ht (s : MeasurableSpace K) (hs : @BorelSpace K _ s) :
      letI := s
      ∀ ν : Measure K, ν.IsHaarMeasure →
        (∫⁻ k : K, φ ((k : G) * g⁻¹) ∂ν) = ∫⁻ k : K, φ (k : G) ∂ν := by
    have heq : s = inherited := hs.measurable_eq.trans hInherited.measurable_eq.symm
    subst s
    intro ν hν
    exact CompactFactorization.lintegral_compact_mul_right_of_modular
      d.iwasawaANCompactHomeomorph d.iwasawaANCompactHomeomorph_apply
      d.isClosed_iwasawaANSubgroup R.isMaximalCompact.1 μ ν φ hφ hcov g⁻¹
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let ν := HarishChandraSchwartz.normalizedHaar K
  have hi := ht (borel K) ⟨rfl⟩ ν inferInstance
  have hf (x : G) : Integrable (fun k : K => w ((k : G) * x)) ν := by
    have hc : Continuous (fun k : K => w ((k : G) * x)) :=
      d.continuous_iwasawaWeight.comp (continuous_subtype_val.mul_const x)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hXi (x : G) :
      ENNReal.ofReal (sphericalXi d x) =
        ∫⁻ k : K, ENNReal.ofReal (w ((k : G) * x)) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (hf x) (ae_of_all _ fun k => hw ((k : G) * x))
  have hwK (k : K) : w (k : G) = 1 := d.iwasawaWeight_coe_compact k
  have hl (k : K) : φ ((k : G) * g⁻¹) = ENNReal.ofReal (w ((k : G) * g⁻¹)) := by
    change ENNReal.ofReal (w ((k : G) * g⁻¹) * w (((k : G) * g⁻¹) * g)) = _
    rw [mul_assoc, inv_mul_cancel, mul_one, hwK, mul_one]
  have hr (k : K) : φ (k : G) = ENNReal.ofReal (w ((k : G) * g)) := by
    change ENNReal.ofReal (w (k : G) * w ((k : G) * g)) = _
    rw [hwK, one_mul]
  simp_rw [hl, hr, ← hXi] at hi
  exact (ENNReal.ofReal_eq_ofReal_iff (sphericalXi_pos d g⁻¹).le (sphericalXi_pos d g).le).mp hi

end Langlands.RealReductive.RealReductiveGroup
