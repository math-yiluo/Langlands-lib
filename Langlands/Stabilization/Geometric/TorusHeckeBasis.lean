import Langlands.Stabilization.Geometric.TorusPointBasis
import Langlands.Stabilization.Geometric.RegularHeckeSeparation
import Langlands.Stabilization.Geometric.RegularCentralHaar

/-! Point interpolation and the normalized orbital basis on the Hecke space of a torus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula Langlands.QuotientIntegration
open MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.TorusPointBasis
open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {i : M.Index}
    (ht : IsTorus (M.component i).G) (hM : Subsingleton M.Index)
    (ζ : W.Character) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j) (K : ArchCompact W V)

/-- With unit mass on the singleton orbit quotient, evaluation is the ordinary integral. -/
def argument (ht : IsTorus (M.component i).G) (hM : Subsingleton M.Index) (p : W.Domain V) :
    RegularArgument W V p.1 where
  point := p.2
  regular v := (W.regular_of_torus ht hM (forgetHeight W V p) v).1
  measure := (torus_unit ht hM p.2).choose

theorem argument_eval (p : W.Domain V) (f : (hecke ζ V hV hz K).space) :
    (argument ht hM p).eval f.val = f.val p := by
  change value (torus_unit ht hM p.2).choose f = _
  rw [torus_value ht hM,(torus_unit ht hM p.2).choose_spec]
  simp [Measure.real]

include ht hM in
theorem interpolate {I : Type*} [Finite I] (p : I → W.Domain V)
    (hd : ∀ k l, l ≠ k → forgetHeight W V (p k) ∉ W.orbit (W.domain V) (p l).1 (p l).2.val)
    (t : I → ℂ) : ∃ f : (hecke ζ V hV hz K).space, ∀ k, f.val (p k) = t k := by
  let := Fintype.ofFinite I
  have one (k : I) : ∃ f : (hecke ζ V hV hz K).space, f.val (p k) ≠ 0 ∧
      ∀ l, l ≠ k → f.val (p l) = 0 := by
    obtain ⟨f,hf,hg⟩ := RegularArgument.separate (hV := hV) (ζ := ζ) hz K
      (fun k => (p k).1) (fun k => argument ht hM (p k))
      (fun k => W.regular_of_torus ht hM (forgetHeight W V (p k))) k (hd k)
    refine ⟨f,?_,fun l hl => (argument_eval ht hM ζ hV hz K (p l) f).symm.trans (hg l hl)⟩
    rw [argument_eval] at hf
    exact fun h => hf.ne (by rw [h]; rfl)
  choose f hf hg using one
  refine ⟨∑ k, (t k / (f k).val (p k)) • f k,fun k => ?_⟩
  rw [Submodule.coe_sum,Finset.sum_apply,Finset.sum_eq_single k]
  · exact div_mul_cancel₀ _ (hf k)
  · intro l _ hl
    change _ * (f l).val (p k) = 0
    rw [hg l k (Ne.symm hl),mul_zero]
  · simp

include ht hM in
theorem hecke_detects : Detects (hecke ζ V hV hz K) := by
  intro x
  obtain ⟨f,hf⟩ := interpolate ht hM ζ hV hz K (fun _ : Unit => x)
    (fun k l h => (h (Subsingleton.elim _ _)).elim) (fun _ => 1)
  exact ⟨f,by rw [hf ()]; exact one_ne_zero⟩

/-- The one-dimensional orbital blocks on the height Hecke space. -/
def heckeBasis (ht : IsTorus (M.component i).G) (hM : Subsingleton M.Index)
    (ζ : W.Character) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j) (K : ArchCompact W V) :
    DistributionBasis ζ V (hecke ζ V hV hz K) :=
  basis ht hM _ (hecke_detects ht hM ζ hV hz K)

theorem hecke_values : (heckeBasis ht hM ζ hV hz K).TorusValues ht hM :=
  values ht hM _ (hecke_detects ht hM ζ hV hz K)

theorem hecke_stableSpan : (heckeBasis ht hM ζ hV hz K).StableSpan :=
  stableSpan ht hM _ (hecke_detects ht hM ζ hV hz K)

theorem hecke_normalization (z : ζ.RegularStableClass V → W.Points V) :
    ∃ P : HaarFamily W V, P.Complete ∧ P.CentralImages ∧
      ∃ N : (heckeBasis ht hM ζ hV hz K).RegularNormalization,
        P.OnLifts N ∧ ∀ δ, (N.lifts δ).centralOffset = z δ := by
  obtain ⟨P,hp,hc⟩ := HaarFamily.nonempty_central W V
  exact ⟨P,hp,hc,(hecke_values ht hM ζ hV hz K).normalization rfl (hp.regularImages ζ) z⟩

end Langlands.Stabilization.Geometric.TorusPointBasis
