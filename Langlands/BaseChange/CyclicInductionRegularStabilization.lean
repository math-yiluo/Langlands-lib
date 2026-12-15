import Langlands.BaseChange.CyclicInductionOrbitalStabilization
import Langlands.BaseChange.TraceVanishingOfOrbitalIntegrals
import Langlands.BaseChange.EllipticLocusClopen
import Langlands.BaseChange.ConjugationBoxOrbitalIntegral

/-! # Regular tests and elliptic stabilization -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Plancherel Filter _root_.Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

universe u w

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {n : ℕ}

local notation "G" => GeneralLinear n F

private theorem exists_elliptic_slice (g : SchwartzBruhat G) (hg : IsRegularSupported g) :
    ∃ f : SchwartzBruhat G, ∀ x, f x =
      if IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0 then g x else 0 := by
  let A := {x : G | IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0}
  have hl : IsLocallyConstant (A.indicator (g : G → ℂ)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have he : ∀ᶠ y in 𝓝 x, g y = g x := g.locallyConstant.eventually_eq x
    by_cases hx : g x = 0
    · filter_upwards [he] with y hy
      simp [Set.indicator, hy, hx]
    have hE : ∀ᶠ y in 𝓝 x, IsRegularElliptic y ↔ IsRegularElliptic x := by
      by_cases h : IsRegularElliptic x
      · filter_upwards [(isOpen_regularElliptic F n).mem_nhds h] with y hy
        exact iff_of_true hy h
      · filter_upwards [(isOpen_setOf_isRegularSemisimple_and_not_isRegularElliptic (F := F) n).mem_nhds
          (show IsRegularSemisimple x ∧ ¬ IsRegularElliptic x from ⟨hg x hx,h⟩)] with y hy
        exact iff_of_false hy.2 h
    filter_upwards [he,hE,isLocallyConstant_determinantOrder_toAdd.eventually_eq x] with y hy hyE hyd
    simp only [Set.indicator, A, Set.mem_ofPred_eq, hy, hyE, hyd]
    split <;> rfl
  have hc : HasCompactSupport (A.indicator (g : G → ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_support_schwartzBruhat g)
    intro x hx
    by_contra h
    exact hx (by simp [Set.indicator, Function.notMem_support.mp h])
  refine ⟨⟨_,hl,hc⟩,fun x => ?_⟩
  exact Set.indicator_apply _ _ _

omit [CharZero F] in
private theorem slice_conj (x y : G) :
    (IsRegularElliptic (y⁻¹ * x * y) ∧ (determinantOrder F n (y⁻¹ * x * y)).toAdd = 0) ↔
    (IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0) := by
  rw [isRegularElliptic_conj_iff, determinantOrder_toAdd_conj]

end

/-- For regular tests it suffices that orbital integrals vanish off the elliptic
    degree-zero locus. -/
def CyclicInductionRegularStabilization : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (g : ℕ → SchwartzBruhat (GeneralLinear n F)),
      (∀ j, IsRegularSupported (g j)) →
      (∀ j (x : GeneralLinear n F), IsRegularSemisimple x →
        ¬ (IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0) →
        ∀ (μx : Measure (glCentralizer x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
          (νx : Measure (LeftQuotient (glCentralizer x))), IsCompatible (glCentralizer x) μ μx νx →
          orbitalIntegral x νx (g j) = 0) →
      (∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V)
        (hρ : IsSquareIntegrable ρ), ρ.IsIrreducible →
        Tendsto (fun j => Character.distribution μ ρ hρ.isAdmissible (g j)) atTop (𝓝 0)) →
      ∀ γ : GeneralLinear n F, IsRegularElliptic γ → (determinantOrder F n γ).toAdd = 0 →
      ∀ j₀ : ℕ, (∀ᶠ x in 𝓝 γ, ∀ j ≥ j₀,
        ∀ (μx : Measure (glCentralizer x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
          (νx : Measure (LeftQuotient (glCentralizer x))), IsCompatible (glCentralizer x) μ μx νx →
          orbitalIntegral x νx (g j) = orbitalIntegral x νx (g j₀)) →
      ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
        (νγ : Measure (LeftQuotient (glCentralizer γ))), IsCompatible (glCentralizer γ) μ μγ νγ →
        orbitalIntegral γ νγ (g j₀) = 0

theorem cyclicInductionRegularStabilization : CyclicInductionRegularStabilization.{u,w} := by
  intro F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro μ _ g hg ho ht γ hγ hd j₀ hs μγ _ _ νγ hνγ
  choose f hf using fun j => exists_elliptic_slice (g j) (hg j)
  have he (j) (x : GeneralLinear n F) (hx : IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0)
      (ν : Measure (LeftQuotient (glCentralizer x))) :
      orbitalIntegral x ν (f j) = orbitalIntegral x ν (g j) := by
    apply orbitalIntegral_congr_orbit
    intro y
    rw [hf, ite_eq_left ((slice_conj x y).mpr hx)]
  rw [← he j₀ γ ⟨hγ,hd⟩]
  refine cyclicInductionOrbitalStabilization.{u,w} F n hn μ f ?_ ?_ γ hγ hd j₀ ?_ μγ νγ hνγ
  · intro j x hx
    by_contra h
    exact hx (by rw [hf, ite_eq_right h])
  · intro V _ _ ρ hρ hirr
    refine (ht ρ hρ hirr).congr' (Eventually.of_forall fun j => ?_)
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply traceVanishingOfOrbitalIntegrals F n μ V ρ hρ.isAdmissible hirr
    intro x hx μx _ _ νx hνx
    by_cases h : IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0
    · apply orbitalIntegral_eq_zero_of_orbit
      intro y
      change g j _ - f j _ = 0
      rw [hf, ite_eq_left ((slice_conj x y).mpr h), sub_self]
    · rw [← ho j x hx h μx νx hνx]
      apply orbitalIntegral_congr_orbit
      intro y
      change g j _ - f j _ = _
      rw [hf, ite_eq_right (mt (slice_conj x y).mp h), sub_zero]
  · have hD : ∀ᶠ x in 𝓝 γ, (determinantOrder F n x).toAdd = 0 := by
      rw [← hd]
      exact isLocallyConstant_determinantOrder_toAdd.eventually_eq γ
    filter_upwards [hs, (isOpen_regularElliptic F n).mem_nhds hγ, hD] with x hx hE hxD
    intro j hj μx _ _ νx hνx
    rw [he j x ⟨hE,hxD⟩, he j₀ x ⟨hE,hxD⟩, hx j hj μx νx hνx]

end Langlands.BaseChange
