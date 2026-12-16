import Langlands.Covering.KazhdanPatterson.KPArchDiagonalCutoff
import Langlands.Covering.KazhdanPatterson.KPArchQuotientFactor
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.OrbitalIntegral

/-! # Integrals on the complex diagonal quotient in upper entry coordinates -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.GeneralLinear Langlands.Archimedean Langlands.BaseChange
open Langlands.Global.RankinSelbergGlobal.ComplexLocalIwasawa
open Langlands.Global.RankinSelbergGlobal.ComplexLocalWhittakerGauge (logTorus)
open Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Operator ENNReal
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {k : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "N" => upperUnipotent k ℂ
local notation "K" => unitaryCompact ℂ k
local notation "A" => Fin k → ℝ
local notation "Z" => UpperEntryPair k → ℂ
local notation "T" => complexDiagonal k

/-- Project an upper unitriangular representative to the left diagonal quotient. -/
def upperCoset (z : Z) : LeftQuotient T :=
  leftQuotientMap T ((upperEntryCoordinates k).symm z : G)

private theorem upperCoset_torus (s : A) (u : N) :
    leftQuotientMap T (logTorus s * u.val) = leftQuotientMap T u.val := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simpa [mul_inv_rev] using logTorus_mem s

private theorem integral_diagonal_weight [MeasurableSpace G] [BorelSpace G]
    (b : (A) → ℝ) (f : LeftQuotient T → ℂ) :
    (∫ p : (A) × N, b (alpha (logTorus p.1 * p.2.val)) •
        f (leftQuotientMap T (logTorus p.1 * p.2.val)) ∂volume.prod unipotentVolume) =
      (∫ t, b t) • ∫ z : Z, f (upperCoset z) := by
  have ha (t : A) (u : N) : alpha (logTorus t * u.val) = t := by
    rw [← torusUnipotent_val, torusUnipotent_as_nak, alpha_iwasawa]
  simp_rw [ha, upperCoset_torus]
  rw [integral_prod_smul b (fun u : N => f (leftQuotientMap T u.val)), unipotentVolume,
    (upperEntryCoordinates k («K» := ℂ)).symm.isClosedEmbedding.integral_map]
  rfl

/-- The same scalar compares all continuous right unitary invariant tests. -/
theorem exists_integral_upperCoset (ν : Measure (LeftQuotient T)) [ν.Regular]
    (hi : ∀ g, MeasurePreserving (rightTranslate T g) ν ν) :
    ∃ c : ℂ, ∀ f : LeftQuotient T → ℂ, Continuous f →
      (∀ g : G, ∀ u : K, f (leftQuotientMap T (g * u.val)) = f (leftQuotientMap T g)) →
      (∫ q, f q ∂ν) = c * ∫ z : Z, f (upperCoset z) := by
  by_cases hz : ν = 0
  · exact ⟨0, by simp [hz]⟩
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have : LocallyCompactSpace G := Units.isOpenEmbedding_val.locallyCompactSpace
  have : SecondCountableTopology G := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have hT := isClosed_complexDiagonal k
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : SecondCountableTopology T := inferInstanceAs (SecondCountableTopology (T : Set G))
  have : BorelSpace T := inferInstanceAs (BorelSpace (T : Set G))
  let μ : Measure G := Measure.haar
  let τ : Measure T := Measure.haar
  have : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant ℂ k μ
  have : τ.IsMulRightInvariant := by
    refine ⟨fun t => ?_⟩
    rw [show (· * t) = (t * ·) from funext (fun s => complexDiagonal_comm s t),
      map_mul_left_eq_self]
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  obtain ⟨ν₀,h₀⟩ := compatibleMeasureExists T hT μ τ
  have := h₀.regular
  obtain ⟨d,hd,hd'⟩ := exists_pos_smul_eq_of_rightInvariant_quotient T hT τ ν ν₀ hz h₀.nonzero
    hi h₀.right_invariant
  obtain ⟨b,hb,hb0,hρ⟩ := exists_diagonal_normalizer τ
  obtain ⟨a,_,ha⟩ := exists_integral_torusUnipotent μ unipotentVolume
  refine ⟨d * (a : ℂ) * (∫ t, b t : ℝ), fun f hf hu => ?_⟩
  let F := fun g : G => b (alpha g) • f (leftQuotientMap T g)
  have hc : Continuous F := (hb.comp continuous_alpha).smul (hf.comp continuous_quotient_mk')
  have hF (g : G) (u : K) : F (g * u.val) = F g := by
    simp only [F, hu, alpha_mul_compact]
  have hr (g : G) : (ENNReal.ofReal (b (alpha g))).toReal = b (alpha g) :=
    ENNReal.toReal_ofReal (hb0 _)
  rw [hd', integral_smul_measure, ENNReal.toReal_ofReal hd.le,
    IsCompatible.integral_eq_integral_smul_comp hT h₀ hρ hf.aestronglyMeasurable]
  simp_rw [hr]
  rw [ha F hc hF]
  unfold F
  rw [integral_diagonal_weight b f]
  simp only [Complex.real_smul, mul_assoc]

end Langlands.KazhdanPatterson.KPArchRadial
