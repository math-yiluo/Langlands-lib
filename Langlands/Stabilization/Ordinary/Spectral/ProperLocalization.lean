import Langlands.Stabilization.Ordinary.Spectral.ContinuousInduction
import Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion

/-! Localizing the proper part of the unitary distribution. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open Filter MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral

universe w u v

/-- A countable family of tests detects almost every label. Each of
their restrictions to a generating family can be approximated by tests
dominated by a finite sum of absolute test values. -/
structure TestLocalization {X T : Type*} [m : MeasurableSpace X] (μ : Measure X)
    (value : T → X → ℂ) where
  regions : Set (Set X)
  generate : m = MeasurableSpace.generateFrom regions
  inter : IsPiSystem regions
  tests : ℕ → T
  detect : ∀ᵐ x ∂μ, ∃ i, value (tests i) x ≠ 0
  approximate : ∀ i, ∀ s ∈ regions, ∃ f : ℕ → T,
    (∀ᵐ x ∂μ, Tendsto (fun j => value (f j) x) atTop (𝓝 (s.indicator (value (tests i)) x))) ∧
    ∃ (n : ℕ) (g : Fin n → T) (c : ℝ), ∀ j, ∀ᵐ x ∂μ,
      ‖value (f j) x‖ ≤ c * ∑ k, ‖value (g k) x‖

namespace TestLocalization

variable {X T : Type*} [MeasurableSpace X] {μ : Measure X} {value : T → X → ℂ}
    (A : TestLocalization μ value) {a b : X → ℂ}

private theorem limit (i : ℕ) {s : Set X} (hs : MeasurableSet s) {f : ℕ → T}
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => value (f j) x) atTop (𝓝 (s.indicator (value (A.tests i)) x)))
    {n : ℕ} {g : Fin n → T} {c : ℝ}
    (hd : ∀ j, ∀ᵐ x ∂μ, ‖value (f j) x‖ ≤ c * ∑ k, ‖value (g k) x‖)
    (ha : ∀ t, Integrable (fun x => a x * value t x) μ) :
    Tendsto (fun j => ∫ x, a x * value (f j) x ∂μ) atTop
      (𝓝 (∫ x in s, a x * value (A.tests i) x ∂μ)) := by
  rw [← integral_indicator hs]
  refine tendsto_integral_of_dominated_convergence
    (fun x => c * ∑ k, ‖a x * value (g k) x‖)
    (fun j => (ha _).aestronglyMeasurable)
    ((integrable_finsetSum _ (fun k _ => (ha (g k)).norm)).const_mul c) ?_ ?_
  · intro j
    filter_upwards [hd j] with x hx
    simp only [norm_mul, ← Finset.mul_sum]
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · filter_upwards [ht] with x hx
    simpa only [Set.indicator, mul_ite, mul_zero] using hx.const_mul (a x)

include A in
theorem separate (ha : ∀ t, Integrable (fun x => a x * value t x) μ)
    (hb : ∀ t, Integrable (fun x => b x * value t x) μ)
    (he : ∀ t, ∫ x, a x * value t x ∂μ = ∫ x, b x * value t x ∂μ) :
    a =ᵐ[μ] b := by
  have h (i : ℕ) : ∀ᵐ x ∂μ, a x * value (A.tests i) x = b x * value (A.tests i) x := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (ha (A.tests i)) (hb (A.tests i))
    intro s hs hfin
    clear hfin
    induction s, hs using MeasurableSpace.induction_on_inter A.generate A.inter with
    | empty => simp
    | basic s h =>
      obtain ⟨f, ht, n, g, c, hd⟩ := A.approximate i s h
      have hm : MeasurableSet s := A.generate ▸ MeasurableSpace.GenerateMeasurable.basic s h
      have l := A.limit i hm ht hd ha
      simp_rw [he] at l
      exact tendsto_nhds_unique l (A.limit i hm ht hd hb)
    | compl s hm ih =>
      rw [setIntegral_compl hm (ha _), setIntegral_compl hm (hb _), ih, he]
    | iUnion f hdis hm ih =>
      rw [integral_iUnion hm hdis (ha _).integrableOn, integral_iUnion hm hdis (hb _).integrableOn]
      exact tsum_congr ih
  filter_upwards [ae_all_iff.mpr h, A.detect] with x hx hd
  obtain ⟨i, hi⟩ := hd
  exact mul_right_cancel₀ hi (hx i)

end TestLocalization

namespace UnitaryExpansion

open LeviInputs.Level ContinuousInduction
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)

def transform (f : L.Tests S.ambient) (π : L.Rep S.ambient) : ℂ :=
  E.ops.ordinary S.ambient π f

abbrev properμ := properMeasure E.families S.ambient

theorem integrable_proper (f : L.Tests S.ambient) :
    Integrable (fun π => spectralCoefficient E.outside S.ambient π * E.transform f π)
      E.properμ := by
  have hi := E.integrable f
  rw [InducingFamilies.spectralMeasure_split] at hi
  exact hi.right_of_add_measure

theorem induced_integral (f : L.Tests S.ambient) :
    E.induced f = ∫ π, spectralCoefficient E.outside S.ambient π * E.transform f π
      ∂E.properμ := by
  rw [properμ, properMeasure, integral_finsetSum_measure
    (integrable_finsetSum_measure.mp (E.integrable_proper f))]
  apply Finset.sum_congr rfl
  intro M _
  by_cases h : M ≤ S.ambient
  · rw [InducingFamilies.part, dite_eq_left h, integral_smul_measure, LeviSystem.measureWeight_smul]
    simp only [IntertwiningComparison.pairIntegral, dite_eq_left h, LeviSystem.weightedTerm,
      dite_eq_left le_rfl, CharacterData.values, SpectralOperators.weighted_self, transform]
  · simp [InducingFamilies.part, IntertwiningComparison.pairIntegral, h]

theorem regular (M : S.Levi) (h : M ≤ S.ambient) (ρ : E.families.disc M) :
    ∀ᵐ ξ ∂E.families.axis h, E.outside.Regular h ρ ξ (E.families.branch h ρ ξ) :=
  (E.compare S.ambient 0).comparison.regular M S.ambient h le_rfl ρ

theorem finite_at_disc (π : L.Rep S.ambient) (hπ : π ∈ E.families.disc S.ambient) :
    Finite (E.families.Occurrence S.ambient π) := by
  let ρ : E.families.disc S.ambient := ⟨π, hπ⟩
  have := E.families.haar (le_refl S.ambient)
  obtain ⟨ξ, he, e, _⟩ := ((E.families.regular le_rfl ρ).and
    (E.regular S.ambient le_rfl ρ)).exists
  have hh : E.families.branch le_rfl ρ ξ = π := by
    simpa only [E.families.diagonal, Multiset.singleton_inj] using he.symm
  rw [← hh]
  exact Finite.of_equiv _ e

variable (hm : MeasurableSet (E.families.disc S.ambient))
    (hn : ∀ {M : S.Levi} (h : M < S.ambient), Nontrivial (L.RelativeTwists h.le))

include hm hn in
theorem proper_avoids : ∀ᵐ π ∂E.properμ, π ∉ E.families.disc S.ambient := by
  let Z : ContinuousInduction E.families S.ambient :=
    ⟨fun _ _ _ => 0, fun _ _ => continuous_const⟩
  rw [properμ, properMeasure, ae_finsetSum_measure_iff]
  intro M hM
  rw [InducingFamilies.part]
  split
  next h =>
    have hl := lt_of_le_of_ne h (Finset.mem_erase.mp hM).1
    have := null_axis E.outside h (hn hl)
    have hr : Z.Regular h := by
      intro ρ
      filter_upwards [E.regular M h ρ] with ξ hξ
      obtain ⟨e, _⟩ := hξ
      exact ⟨e, fun _ => by simp [Z]⟩
    apply Measure.ae_smul_measure
    rw [InducingFamilies.induced, Measure.ae_sum_iff]
    intro ρ
    exact (ae_map_iff (E.families.measurable h ρ) hm.compl).mpr
      (Z.avoids_diagonal h ρ hr)
  next => simp

def difference (π : L.Rep S.ambient) : ℂ :=
  spectralCoefficient E.outside S.ambient π - InducingSum.diagonal E.labels S.ambient π

include hm hn

theorem difference_ae : E.difference =ᵐ[E.properμ] spectralCoefficient E.outside S.ambient := by
  filter_upwards [E.proper_avoids hm hn] with π hπ
  simp [difference, InducingSum.diagonal, hπ]

theorem difference_integrable (f : L.Tests S.ambient) :
    Integrable (fun π => E.difference π * E.transform f π) E.properμ := by
  refine (E.integrable_proper f).congr ?_
  filter_upwards [E.difference_ae hm hn] with π hπ using congrArg (· * E.transform f π) hπ.symm

theorem difference_integral (f : L.Tests S.ambient) :
    E.induced f = ∫ π, E.difference π * E.transform f π ∂E.properμ := by
  rw [E.induced_integral]
  apply integral_congr_ae
  filter_upwards [E.difference_ae hm hn] with π hπ using congrArg (· * E.transform f π) hπ.symm

theorem recover (A : ContinuousInduction E.families S.ambient)
    (ha : ∀ {M : S.Levi} (h : M < S.ambient), A.Regular h.le)
    (models : ∀ M < S.ambient, ∀ ρ : E.families.disc M,
      FibreModel (E.labels.labels M) (E.labels.classes M ρ))
    (profiles : ∀ M < S.ambient, (E.labels.component M).FiniteProfiles t)
    (cut : TestLocalization E.properμ E.transform)
    (hi : ∀ f, Integrable (fun π => A.proper π * E.transform f π) E.properμ)
    (he : ∀ f, ∫ π, A.proper π * E.transform f π ∂E.properμ = E.induced f) :
    A.proper = E.difference := by
  have he' := cut.separate hi (E.difference_integrable hm hn)
    (fun f => (he f).trans (E.difference_integral hm hn f))
  exact funext (A.recover_proper E.outside models profiles E.finite_at_disc ha
    (fun M h => E.regular M h.le) hn he')

end UnitaryExpansion
end Langlands.Stabilization.Ordinary.Spectral
