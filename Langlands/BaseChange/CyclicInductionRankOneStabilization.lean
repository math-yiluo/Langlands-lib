import Langlands.BaseChange.CyclicInductionRegularStabilization
import Langlands.BaseChange.DiscreteSeriesEllipticTraceSum
import Langlands.BaseChange.RankOneSigmaLiftNorm
import Langlands.BaseChange.RankOneCyclicOrbitalGeometry
import Langlands.BaseChange.EllipticCharacterCentralProduct

/-! # Translation of stabilized values in rank one -/

noncomputable section
namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Plancherel Filter _root_.Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open private isRegularSemisimple_rankOne from Langlands.BaseChange.RankOneSigmaLiftNorm
open scoped Classical

universe u w

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  glMeasurableSpace glBorelSpace

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "G" => GeneralLinear 1 F

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- In rank one, the orbital integral is evaluation times the quotient mass. -/
theorem rankOne_orbital_value (x : G) (ν : Measure (LeftQuotient (glCentralizer x))) (f : G → ℂ) :
    orbitalIntegral x ν f = ν.real Set.univ • f x := by
  have heq : twistedOrbitFunction (MonoidHom.id _) x f = fun _ => f x := by
    funext q
    induction q using Quotient.inductionOn with
    | h y => rw [twistedOrbitFunction_mk, MonoidHom.id_apply, rankOne_inv_mul_mul_eq]
  rw [orbitalIntegral, twistedOrbitalIntegral, heq, integral_const]

/-- For a compatible quotient measure the evaluation factor is nonzero. -/
theorem rankOne_orbital_mass_ne_zero (μ : Measure G) [μ.IsHaarMeasure] (x : G)
    (μx : Measure (glCentralizer x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer x))) (hν : IsCompatible (glCentralizer x) μ μx ν) :
    ν.real Set.univ ≠ 0 := by
  have hH (y : G) : y ∈ glCentralizer x := by rw [glCentralizer_rankOne]; exact Subgroup.mem_top _
  have : Subsingleton (LeftQuotient (glCentralizer x)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun s t =>
      Quotient.sound (QuotientGroup.rightRel_apply.mpr (hH (t * s⁻¹)))⟩
  have : Finite (LeftQuotient (glCentralizer x)) := Finite.of_subsingleton
  have : CompactSpace (LeftQuotient (glCentralizer x)) := Finite.compactSpace
  let := hν.regular
  exact ENNReal.toReal_ne_zero.mpr
    ⟨Measure.measure_univ_eq_zero.not.mpr hν.nonzero, isCompact_univ.measure_ne_top⟩

/-- A discrete series in rank one acts through a character. -/
theorem rankOne_squareIntegrable_character {V : Type w} [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ G V} (hτ : IsSquareIntegrable τ) :
    ∃ χ : G →* ℂˣ, ∀ x v, τ x v = (χ x : ℂ) • v := by
  obtain ⟨χ,hχ⟩ := exists_hasCentralCharacterRep_of_isSquareIntegrable hτ
  let ι : G →* Subgroup.center G := (MonoidHom.id G).codRestrict _ fun x =>
    Subgroup.mem_center_iff.mpr fun y => RankinSelberg.rankOne_mul_comm y x
  exact ⟨χ.comp ι, fun x => hχ (ι x)⟩
end

/-- Suppose every discrete series trace tends to zero except possibly those
    with a common scalar action at a unit. Then values stabilizing locally at
    two points related by that unit transform by the same scalar. -/
def CyclicInductionRankOneStabilization : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (μ : Measure (GeneralLinear 1 F)) [μ.IsHaarMeasure]
    (g : ℕ → SchwartzBruhat (GeneralLinear 1 F)),
    (∀ j x, (determinantOrder F 1 x).toAdd ≠ 0 → g j x = 0) →
    ∀ (a : GeneralLinear 1 F), (determinantOrder F 1 a).toAdd = 0 → ∀ c : ℂ,
    (∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ (GeneralLinear 1 F) V)
      (hτ : IsSquareIntegrable τ), τ.IsIrreducible →
      Tendsto (fun j => Character.distribution μ τ hτ.isAdmissible (g j)) atTop (𝓝 0) ∨
      ∀ v, τ a⁻¹ v = c • v) →
    ∀ x : GeneralLinear 1 F, (determinantOrder F 1 x).toAdd = 0 →
    ∀ k, (∀ᶠ y in 𝓝 x, ∀ j ≥ k, g j y = g k y) →
      (∀ᶠ y in 𝓝 (a * x), ∀ j ≥ k, g j y = g k y) → g k (a * x) = c * g k x

set_option maxHeartbeats 900000 in
theorem cyclicInductionRankOneStabilization : CyclicInductionRankOneStabilization.{u,w} := by
  intro F _ _ _ _ _ μ _ g hs a ha c ht x hx k h₁ h₂
  let f (j : ℕ) := Hecke.TestFunction.leftTranslate a⁻¹ (g j) - c • g j
  have hf (j y) : f j y = g j (a * y) - c * g j y := by
    change Hecke.TestFunction.leftTranslate a⁻¹ (g j) y - c • g j y = _
    rw [Hecke.TestFunction.leftTranslate_apply, inv_inv, smul_eq_mul]
  have he (y : GeneralLinear 1 F) := isRegularElliptic_of_isRegularSemisimple_one y
    (isRegularSemisimple_rankOne y)
  obtain ⟨μx,_,_,ν,hν⟩ := exists_regular_orbital_measures F 1 μ x (he x).1
  have hz : orbitalIntegral x ν (f k) = 0 := by
    refine cyclicInductionRegularStabilization.{u,w} F 1 Nat.one_pos μ f
      (fun _ y _ => (he y).1) ?_ ?_ x (he x) hx k ?_ μx ν hν
    · intro j y _ hy μy _ _ νy _
      have h : (determinantOrder F 1 y).toAdd ≠ 0 := fun h => hy ⟨he y,h⟩
      rw [rankOne_orbital_value, hf, hs j y h, hs j (a * y) (by
        rwa [determinantOrder_toAdd_mul, ha, zero_add]), mul_zero, sub_self, smul_zero]
    · intro V _ _ τ hτ hi
      have hlim (z : ℂ) (hz : ∀ v, τ a⁻¹ v = z • v) (j : ℕ) :
          Character.distribution μ τ hτ.isAdmissible (f j) =
            (z - c) * Character.distribution μ τ hτ.isAdmissible (g j) := by
        simp only [f, map_sub, map_smul, distribution_leftTranslate_of_scalar μ τ _ _ z hz,
          smul_eq_mul, sub_mul]
      rcases ht τ hτ hi with h|h
      · obtain ⟨χ,hχ⟩ := rankOne_squareIntegrable_character hτ
        simp_rw [hlim _ (hχ a⁻¹)]
        simpa only [mul_zero] using h.const_mul ((χ a⁻¹ : ℂ) - c)
      simp_rw [hlim c h, sub_self, zero_mul]
      exact tendsto_const_nhds
    · filter_upwards [h₁, (continuous_const.mul continuous_id).continuousAt.eventually h₂] with y hy hy'
      intro j hj μy _ _ νy _
      change ∀ j ≥ k, g j (a * y) = g k (a * y) at hy'
      rw [rankOne_orbital_value, rankOne_orbital_value, hf, hf, hy j hj, hy' j hj]
  rw [rankOne_orbital_value, hf, smul_eq_zero] at hz
  exact sub_eq_zero.mp (hz.resolve_left (rankOne_orbital_mass_ne_zero μ x μx ν hν))

end Langlands.BaseChange
