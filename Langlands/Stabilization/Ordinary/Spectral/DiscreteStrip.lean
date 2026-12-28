import Langlands.Stabilization.Ordinary.Spectral.ExpansionStrip
import Langlands.Stabilization.Ordinary.Spectral.FiniteSlices

/-! # Propagation of a strip obtained from ordinary discrete estimates -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers Multiplier

universe w u v
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A)

/-- A single width for ordinary, residual and endoscopic slices at every
nonnegative radius. -/
def DiscreteStrip (size : ∀ j, P.Ω j → ℝ) (i : ι) (r : ℝ) (x : (A.site i).Test) : Prop :=
  ∀ t, 0 ≤ t → ∀ ω, r < size i ω → P.traceSlice i id ω t x = 0 ∧
    P.residualSlice i id ω t x = 0 ∧ P.endoscopicSlice i id ω t x = 0

variable {P} {i : ι} {x y : (A.site i).Test} {size : ∀ j, P.Ω j → ℝ} {r : ℝ}

theorem DiscreteStrip.lifted (h : P.DiscreteStrip size i r x)
    (hl : ∀ t, 0 ≤ t → ∃ b : P.Ω i → ℂ, P.Lifted b i id t x y) :
    P.DiscreteStrip size i r y := by
  intro t ht ω hω
  obtain ⟨b, hb⟩ := hl t ht
  obtain ⟨ho, hr, he⟩ := h t ht ω hω
  rw [hb.trace_eq, hb.residual_eq, hb.endoscopic_eq, ho, hr, he, mul_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- The input may bound grouped ordinary slices after cancellation within
each label. Only the active classes at each test enter the bound. -/
theorem discreteStrip_of_trace
    (hpush : ∀ j c r, ∃ R, ∀ ν, size (A.next j c) ν ≤ r → size j (P.push j c ν) ≤ R)
    (htr : ∀ j (a : (A.site j).Test), ∃ r : ℝ, 0 ≤ r ∧ ∀ t, 0 ≤ t → ∀ ω,
      P.traceSlice j id ω t a ≠ 0 → size j ω ≤ r)
    (i : ι) (x : (A.site i).Test) : ∃ r : ℝ, 0 ≤ r ∧ P.DiscreteStrip size i r x := by
  induction i using (measure A.rank).wf.induction with
  | h i ih =>
    obtain ⟨r, hr, ho⟩ := htr i x
    have hchild (c : ProperClass (A.site i).S) : ∃ R : ℝ, ∀ t, 0 ≤ t → ∀ ω, R < size i ω →
        P.residualSlice (A.next i c) (id ∘ P.push i c) ω t
          ((A.link i c).valid.representative x) = 0 := by
      let f := (A.link i c).valid.representative x
      obtain ⟨u, _, hu⟩ := ih (A.next i c) (A.decrease i c) f
      obtain ⟨R, hR⟩ := hpush i c u
      refine ⟨R, fun t ht ω hω => ?_⟩
      refine (P.residualSlice_fibre (A.next i c) id (P.push i c) ω t f).unique
        (hasSum_zero.congr_fun ?_)
      intro ν
      apply (hu t ht ν.val ?_).2.1
      exact lt_of_not_ge fun h => hω.not_ge (ν.property ▸ hR ν.val h)
    choose R hR using hchild
    obtain ⟨m, hm⟩ := ((A.active i x).finite_toSet.image R).bddAbove
    refine ⟨max r m, hr.trans (le_max_left _ _), ?_⟩
    intro t ht ω hbad
    have htrace : P.traceSlice i id ω t x = 0 := by
      by_contra hn
      exact hbad.not_ge ((ho t ht ω hn).trans (le_max_left _ _))
    have hproper : P.properSlice i id ω t x = 0 := by
      rw [properSlice, combine_apply]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hle : R c ≤ max r m := (show R c ≤ m from hm ⟨c, hc, rfl⟩).trans (le_max_right _ _)
      rw [term, hR c _ (add_nonneg ht (A.link i c).shift.coe_nonneg) ω (hle.trans_lt hbad), mul_zero]
    refine ⟨htrace, ?_, ?_⟩
    · rw [P.residualSlice_eq, LinearMap.sub_apply, htrace, hproper, sub_zero]
    · by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
      · rw [P.endoscopicSlice_quasi i hq, htrace]
      · rw [endoscopicSlice, ite_eq_right hq, add_zero, hproper]

variable (P) {V W : ι → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℝ (V j)]
  [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
  [∀ j, Group (W j)] [∀ j, Fintype (W j)]
  {ρ : ∀ j, W j →* V j ≃ₗᵢ[ℝ] V j} (Z : ∀ j, Representatives (ρ j) (P.Ω j))

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

/-- The growth and scalar action hypotheses are needed only for the ordinary
component of each site. The final strip works for all lifted multipliers. -/
theorem discreteStrip_of_estimates
    (hf : ∀ j s, 0 ≤ s → ∀ d, ((A.site j).data.component d).FiniteProfiles s)
    (hpush : ∀ j c r, ∃ R, ∀ ν,
      ‖Complex.reCLM.comp ((Z (A.next j c)).z ν)‖ ≤ r →
      ‖Complex.reCLM.comp ((Z j).z (P.push j c ν))‖ ≤ R)
    (he : ∀ j (a : (A.site j).Test), ∃ (u : (V j → ℂ) → (A.site j).Test) (k r : ℝ),
      PointwiseEstimate (ρ j) (fun t g => (A.site j).ordinary t (u g)) k r ∧
      ∀ t, 0 ≤ t → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest (ρ j) N g →
        Realizes t (fun π => laplace g ((Z j).z (label (P.coord j) π))) a (u g))
    (i : ι) (x : (A.site i).Test) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ y : (A.site i).Test,
      (∀ t, 0 ≤ t → ∃ b : P.Ω i → ℂ, P.Lifted b i id t x y) →
      P.DiscreteStrip (fun j ω => ‖Complex.reCLM.comp ((Z j).z ω)‖) i r y := by
  have htrace (j : ι) (a : (A.site j).Test) : ∃ r : ℝ, 0 ≤ r ∧ ∀ t, 0 ≤ t → ∀ ω,
      P.traceSlice j id ω t a ≠ 0 → ‖Complex.reCLM.comp ((Z j).z ω)‖ ≤ r := by
    obtain ⟨u, k, r, h, hu⟩ := he j a
    have hd : FiniteExpansion (Z j) (fun t g => (A.site j).ordinary t (u g))
        (fun t ω => P.traceSlice j id ω t a) := by
      intro t ht
      constructor
      · refine ((P.finite_visibleLabels hf j t ht a).image id).subset fun ω hω => ?_
        exact Classical.byContradiction fun hn => hω (P.traceSlice_zero hn)
      · intro N hN g hg
        refine (P.hasSum_traceSlice j id t (u g)).congr_fun fun ω => ?_
        exact ((hu t ht N hN g hg).slice_eq (A.site j).level ((A.site j).estimated t)
          (P.coord j) (b := fun ν => laplace g ((Z j).z ν)) ω).symm
    exact hd.strip h
  obtain ⟨r, hr, hs⟩ := discreteStrip_of_trace (P := P)
    (size := fun j ω => ‖Complex.reCLM.comp ((Z j).z ω)‖) hpush htrace i x
  exact ⟨r, hr, fun _ hy => hs.lifted hy⟩

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
