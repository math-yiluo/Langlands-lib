import Langlands.Stabilization.Ordinary.Spectral.CentralTransport
import Langlands.Stabilization.Ordinary.Spectral.PlancherelControl
import Langlands.Stabilization.Ordinary.Spectral.LevelElimination

/-! # Transport from matching ambient tests on each proper transfer -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open Filter
open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open AdelicDiscrete DiscretePowers Multiplier DiscreteCoverage

universe w u v
variable {F : Type} [Field F] [NumberField F]

namespace AdelicDiscrete

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

/-- The given operator relates lifts of the two tests, with no requirement
that all ambient lifts induce the same projected action. -/
def AmbientPair (T : Operators D) (x y : Tests D) : Prop :=
  ∀ i, ∃ f : (D.component i).A.D.ordinary.space,
    (D.component i).A.project ((D.component i).A.D.toNormOne f) = (x i).val ∧
    (D.component i).A.project ((D.component i).A.D.toNormOne ((T.preserves i).action f)) = (y i).val

theorem AmbientPair.of_transform (T : Operators D) (M : D.Level) (f : Tuples M) :
    AmbientPair T (extend M (input M f)) (extend M (transform M T 1 f)) := by
  refine fun i => ⟨(f i).val, (adelic_transform M T 0 f i).symm, ?_⟩
  have h := (adelic_transform M T 1 f i).symm
  rw [pow_one] at h
  exact h

end AdelicDiscrete

namespace DiscreteInduction.Diagram.Parameters

variable {ι : Type u} {A : Diagram.{w,u} F ι} (P : Parameters.{w,u,v} A)
  {V W : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
  [∀ i, Group (W i)] {ρ : ∀ i, W i →* V i ≃ₗᵢ[ℝ] V i}
  (Z : ∀ i, Representatives (ρ i) (P.Ω i))
  (T : ∀ i c, MultiplierPullback (Z i) (Z (A.next i c)) (P.push i c))
  (op : ∀ i, (V i → ℂ) → Operators (A.site i).data)

/-- Ordinary scalar law and matching of transferred test pairs under
one application of the pulled multiplier. -/
def TransferPairs : Prop :=
  ∀ i (N : ℝ), 0 < N → ∀ a, BoundedTest (ρ i) N a →
    (∀ t, 0 ≤ t → ScalarLaw (op i a) t
      (fun π => laplace a ((Z i).z (label (P.coord i) π)))) ∧
    ∀ x y, AmbientPair (op i a) x y → ∀ c,
      ∃ f g : (A.site (A.next i c)).Test,
        (A.link i c).levels.kernel.mkQ f = (A.link i c).valid.transferMap x ∧
        (A.link i c).levels.kernel.mkQ g = (A.link i c).valid.transferMap y ∧
        AmbientPair (op (A.next i c) ((T i c).pull a)) f g

namespace TransferPairs

variable {P Z T op}

/-- A pair at a lower site may use any multiplier realizing the prescribed
scalar function after composition with the current map of labels. -/
def transport (h : P.TransferPairs Z T op) {Λ : Type v} (b : Λ → ℂ) : P.Transport b where
  pairs i p _ x y := ∃ (N : ℝ) (a : V i → ℂ), 0 < N ∧ BoundedTest (ρ i) N a ∧
    (∀ κ, laplace a ((Z i).z κ) = b (p κ)) ∧ AmbientPair (op i a) x y
  realizes := by
    rintro i p t x y ht ⟨N, a, hN, ha, he, hxy⟩
    refine ⟨op i a, fun π => ?_, hxy⟩
    have hs := (h i N hN a ha).1 t ht π
    simpa only [he, label, Function.comp_apply] using hs
  step := by
    rintro i p t x y _ ⟨N, a, hN, ha, he, hxy⟩ c
    obtain ⟨f, g, hf, hg, hfg⟩ := (h i N hN a ha).2 x y hxy c
    obtain ⟨M, hM, hb⟩ := (T i c).bounded N hN a ha
    exact ⟨f, g, hf, hg, M, (T i c).pull a, hM, hb,
      fun κ => ((T i c).transform N hN a ha κ).trans (he _), hfg⟩

theorem transports (h : P.TransferPairs Z T op) (i : ι) (M : (A.site i).data.Level)
    (f : Tuples M) : Transports (Z i) M (input M f) (fun g => transform M (op i g) 1 f) := by
  intro t _ N hN g hg
  exact ⟨h.transport _, N, g, hN, hg, fun _ => rfl, AmbientPair.of_transform _ M f⟩

/-- Every original test admits these realizations after a common finite
level enlargement, independent of the multiplier and spectral radius. -/
theorem eventually_transports (h : P.TransferPairs Z T op) (i : ι)
    (L : (A.site i).data.Level) (x : L.Tests) :
    ∀ᶠ S : Finset (Place F) in atTop, ∃ M : (A.site i).data.Level, M.V = S ∧
      ∃ (e : Refines L M) (f : Tuples M), input M f = e.enlarge x ∧
      Transports (Z i) M (e.enlarge x) (fun g => transform M (op i g) 1 f) := by
  filter_upwards [eventually_input L x] with S hs
  obtain ⟨M, hM, e, f, hf⟩ := hs
  exact ⟨M, hM, e, f, hf, hf ▸ h.transports i M f⟩

/-- Combine the transfer step with the uniform support bound. The proper
Levi comparison may hold only for sufficiently wide strips. -/
theorem transportAt [∀ i, Fintype (W i)] (h : P.TransferPairs Z T op)
    (hp : ∀ j a, (Z j).PlancherelControl (P.coord j) a) (i : ι)
    (M : (A.site i).data.Level) (f : Tuples M) (τ : ℝ) (E : ℝ → M.Tests → ℂ)
    (he : ∀ᶠ r : ℝ in atTop, ∃ k : ℝ, 0 < k ∧ LeviEstimate (ρ i) r k τ
      (fun t g => E t (transform M (op i g) 1 f))) :
    TransportAt (Z i) M τ E (input M f) := by
  obtain ⟨r, hr, hs⟩ := P.supported_of_shifts Z (fun j c => (T j c).strip)
    (fun j a => (hp j a).shifts) i (extend M (input M f))
  obtain ⟨s, hrs, k, hk, hE⟩ := ((eventually_ge_atTop r).and he).exists
  refine ⟨fun j κ => ‖Complex.reCLM.comp ((Z j).z κ)‖, s, k, _, hr.trans hrs, hk,
    ?_, fun _ => le_rfl, h.transports i M f, hE⟩
  exact fun t κ hκ => hs t κ (hrs.trans_lt hκ)

end TransferPairs
end DiscreteInduction.Diagram.Parameters
end Langlands.Stabilization.Ordinary.Spectral
