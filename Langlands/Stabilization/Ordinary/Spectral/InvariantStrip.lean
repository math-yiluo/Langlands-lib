import Langlands.Stabilization.Ordinary.Spectral.UnitaryStrip
import Langlands.Stabilization.Ordinary.Spectral.DiscreteStrip

/-! # A common discrete strip from invariant estimates at cofinal levels -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

open Filter
open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers DiscreteCoverage Multiplier

universe w u v p q z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A)

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

section Site

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {i : ι} (Z : Representatives ρ (P.Ω i))

/-- Data at one level. The proper comparison only needs a common strip
for each fixed input, uniformly over the positive radii. -/
structure InvariantModel (M : (A.site i).data.Level) where
  I : InvariantTuple.{w,p,q} M
  op : (V → ℂ) → Operators (A.site i).data
  scalar : ∀ t, 0 ≤ t → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
    ScalarLaw (op g) t (fun π => laplace g (Z.z (label (P.coord i) π)))
  estimate : ∀ f : Tuples M, Estimate ρ (fun t g => I.atRadius t (transform M (op g) 1 f))
  comparison : ∀ f : Tuples M, ∃ r, ∀ t : ℝ, 0 < t → ∃ U : UnitaryTuple.{w,p,q,z} I t,
    U.StripComparison ρ r (input M f) (fun g => transform M (op g) 1 f)

variable {P Z} {M : (A.site i).data.Level}

theorem InvariantModel.pointwise (H : P.InvariantModel Z M) (f : Tuples M) :
    ∃ k r, PointwiseEstimate ρ
      (fun t g => discreteAt (A.site i).data M t (transform M (H.op g) 1 f)) k r := by
  obtain ⟨_, hc⟩ := H.comparison f
  exact UnitaryTuple.pointwise_discrete (H.estimate f) hc

variable (P Z)

/-- Choose the model after lifting the given adelic test to an ambient tuple.
The same tuple works for every multiplier and every radius. -/
theorem realizes_of_invariant
    (h : ∀ L, Refines (A.site i).level L → ∃ M, Refines L M ∧ Nonempty (P.InvariantModel Z M))
    (x : (A.site i).Test) :
    ∃ (u : (V → ℂ) → (A.site i).Test) (k r : ℝ),
      PointwiseEstimate ρ (fun t g => (A.site i).ordinary t (u g)) k r ∧
      ∀ t, 0 ≤ t → ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
        Realizes t (fun π => laplace g (Z.z (label (P.coord i) π))) x (u g) := by
  obtain ⟨L, hL, ⟨g, rfl⟩, _⟩ := AdelicDiscrete.pair (A.site i).level x x
  obtain ⟨_, N, _, hN, f, hf⟩ := (DiscretePowers.eventually_input L g).exists
  obtain ⟨M, e, ⟨H⟩⟩ := h N
    ⟨hL.le.trans hN.le, hN.levels.trans hL.levels, hN.torus.trans hL.torus⟩
  let b := DiscretePowers.enlarge e f
  have hb : input M b = e.enlarge (input N f) := transform_enlarge e (H.op 0) 0 f
  have hx : extend M (input M b) = extend L g := by
    rw [hb, hf]
    funext j
    exact (e.adelic_enlarge (hN.enlarge g) j).trans (hN.adelic_enlarge g j)
  obtain ⟨k, r, hp⟩ := H.pointwise b
  refine ⟨fun a => extend M (transform M (H.op a) 1 b), k, r, hp, ?_⟩
  intro t ht R hR a ha
  rw [← hx]
  exact realizes_transform _ (H.scalar t ht R hR a ha) M b

end Site

variable {V W : ι → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℝ (V j)]
  [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
  [∀ j, Group (W j)] [∀ j, Fintype (W j)]
  {ρ : ∀ j, W j →* V j ≃ₗᵢ[ℝ] V j} (Z : ∀ j, Representatives (ρ j) (P.Ω j))

/-- A single strip for the three discrete comparisons on all lifts of the
fixed test. Only the ordinary invariant estimates are required at the sites. -/
theorem discreteStrip_of_invariant
    (hf : ∀ j s, 0 ≤ s → ∀ d, ((A.site j).data.component d).FiniteProfiles s)
    (hpush : ∀ j c r, ∃ R, ∀ ν,
      ‖Complex.reCLM.comp ((Z (A.next j c)).z ν)‖ ≤ r →
      ‖Complex.reCLM.comp ((Z j).z (P.push j c ν))‖ ≤ R)
    (h : ∀ j L, Refines (A.site j).level L → ∃ M, Refines L M ∧
      Nonempty (P.InvariantModel (Z j) M))
    (i : ι) (x : (A.site i).Test) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ y : (A.site i).Test,
      (∀ t, 0 ≤ t → ∃ b : P.Ω i → ℂ, P.Lifted b i id t x y) →
      P.DiscreteStrip (fun j ω => ‖Complex.reCLM.comp ((Z j).z ω)‖) i r y :=
  P.discreteStrip_of_estimates Z hf hpush (fun j => P.realizes_of_invariant (Z j) (h j)) i x

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
