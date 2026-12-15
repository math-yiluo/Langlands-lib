import Langlands.Covering.KazhdanPatterson.KPPrincipalWeyl
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.BaseChange.CompactCharacterDiscriminantBoundProof
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.Representation.Character.CornerTrace

/-! # Principal dimensions of ordinary admissible representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory ValuativeRel BaseChange JacquetLanglands Conductor HarmonicAnalysis

namespace PrincipalLayer

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
local notation "G" => GeneralLinear (r+1) F
local notation "K" => principalLevelOpenSubgroup F r
local notation "Δ" => kpWeylDiscriminantFactor

/-- A common discriminant estimate on the integral subgroup controls the norm
integrals of all the densities in the estimate. -/
theorem principal_integral_bound [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m → ∀ θ : G → ℂ,
      IntegrableOn θ (K (m*2)) μ →
      (∀ g ∈ K (m*2), IsRegularSemisimple g → ‖θ g‖ * Δ g ≤ B) →
      (∫ g in K (m*2), ‖θ g‖ ∂μ) ≤ μ.real (K (m*2)) *
        (C * (Nat.card 𝓀[F] : ℝ) ^ (m*((r+1)*r))) := by
  obtain ⟨C,hC,he⟩ := principalWeyl F r μ
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro m hm θ hi hθ
  have hr : ∀ᵐ g ∂μ, IsRegularSemisimple g := by
    obtain rfl : ‹MeasurableSpace G› = borel _ := BorelSpace.measurable_eq
    exact ae_iff.mpr ((regularSemisimpleOpenConull F _).2 μ)
  have hd : LocallyIntegrable (fun g : G => (Δ g)⁻¹) μ :=
    generalLinearInverseDiscriminantLocalIntegrability F _ μ
  have h := hd.integrableOn_isCompact (isCompact_principalLevelOpenSubgroup F r (m*2))
  calc
    _ ≤ ∫ g in K (m*2), (Δ g)⁻¹ * B ∂μ := by
      refine integral_mono_ae hi.norm (h.integrable.mul_const B) ?_
      filter_upwards [ae_restrict_mem (K (m*2)).isOpen.measurableSet, ae_restrict_of_ae hr] with g hg hreg
      exact (le_inv_mul_iff₀ (kpWeylDiscriminantFactor_pos hreg)).mpr
        ((mul_comm _ _).trans_le (hθ g hg hreg))
    _ = _ := by rw [integral_mul_const, he m hm]; ring

/-- Integral of a trace density on a compact open subgroup. -/
theorem integral_trace_density {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [MeasurableSpace E] [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    (ν : Measure E) [ν.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ E V) (ha : IsAdmissible ρ) (θ : E → ℂ)
    (hθ : ∀ f : SchwartzBruhat E, Character.distribution ν ρ ha f = ∫ g, f g * θ g ∂ν)
    (J : OpenSubgroup E) (hJ : IsCompact (J : Set E)) :
    ‖∫ g in J, θ g ∂ν‖ = ν.real J * (Module.finrank ℂ (fixedVectors ρ J.toSubgroup) : ℝ) := by
  have he : (∫ g in J, θ g ∂ν) = (ν.real J : ℂ) * Module.finrank ℂ (fixedVectors ρ J.toSubgroup) := by
    rw [← Character.distribution_subgroupIndicator ν ρ ha J hJ, hθ,
      ← integral_indicator J.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards with g
    change _ = (J : Set E).indicator (fun _ => (1 : ℂ)) g * θ g
    by_cases hg : g ∈ (J : Set E) <;> simp [hg]
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, Complex.norm_natCast]

end PrincipalLayer

/-- Fixed vectors in an ordinary irreducible admissible representation grow at most
as the reciprocal Weyl factor averaged at even levels. -/
def KPLinearPrincipalBoundStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (r+1) F) V), IsAdmissible ρ → ρ.IsIrreducible →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      (Module.finrank ℂ (fixedVectors ρ (principalLevelSubgroup F r (m*2))) : ℝ) ≤
        C * (Nat.card 𝓀[F] : ℝ) ^ (m*((r+1)*r))

theorem kpLinearPrincipalBound : KPLinearPrincipalBoundStatement := by
  intro F _ _ _ _ _ r V _ _ ρ ha hi
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  let : MeasurableSpace (GeneralLinear (r+1) F) := borel _
  have : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear (r+1) F) := Measure.haar
  obtain ⟨θ,hθ,hl⟩ := characterLocalIntegrability F _ ρ ha hi
  obtain ⟨B,hB⟩ := compactCharacterDiscriminantBound F _ ρ ha hi _
    (isCompact_principalLevelOpenSubgroup F r 0)
  obtain ⟨C,hC,h⟩ := PrincipalLayer.principal_integral_bound μ (max B 0) (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro m hm
  let J := principalLevelOpenSubgroup F r (m*2)
  have hJ := isCompact_principalLevelOpenSubgroup F r (m*2)
  have hp : 0 < μ.real J := ENNReal.toReal_pos (J.isOpen.measure_ne_zero μ ⟨1,J.one_mem⟩) hJ.measure_ne_top
  apply le_of_mul_le_mul_left _ hp
  have he := PrincipalLayer.integral_trace_density μ ρ ha θ (hθ μ).2 J hJ
  refine he.ge.trans ((norm_integral_le_integral_norm θ).trans
    (h m hm θ ((hθ μ).1.integrableOn_isCompact hJ) ?_))
  intro g hg hr
  exact (hB g (principalLevelSubgroup_antitone F r (Nat.zero_le _) hg) _ hr
    (hθ.hasCharacterValue (hl g hr))).trans (le_max_left _ _)

end Langlands.KazhdanPatterson
