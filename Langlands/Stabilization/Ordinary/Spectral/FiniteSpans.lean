import Langlands.Stabilization.Ordinary.Spectral.FiniteElimination

/-! # Spans of tests admitting elimination after enlargement -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscreteCoverage DiscreteDomain DiscretePowers Multiplier TestRestrictions

universe w u v y
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A) (i : ι)

/-- The local spectra for one label and the full comparison on the
restricted space, at a level where the test belongs to the product span. -/
def FiniteProductAt (M : (A.site i).data.Level) {Δ : Type*} (rows : Δ → M.Tests →ₗ[ℂ] ℂ)
    (U : Submodule ℂ M.Tests) (E : ℝ → M.Tests → ℂ) (S : M.Tests →ₗ[ℂ] ℂ) (g : M.Tests) : Prop :=
  ∃ (V W B : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : Group W)
    (_ : FiniteDimensional ℝ V) (_ : MeasurableSpace V) (_ : BorelSpace V) (_ : Fintype W)
    (ρ : W →* V ≃ₗᵢ[ℝ] V) (Z : Representatives ρ (P.Ω i))
    (_ : DecidableEq B) (_ : Fintype B) (H : B → Type y) (_ : ∀ v, AddCommGroup (H v))
    (_ : ∀ v, Module ℂ (H v)) (p : MultilinearMap ℂ H M.Tests) (allowed : (∀ v, H v) → Prop)
    (Q : ProductConditions p allowed rows),
    g ∈ products p allowed ∧ g ∈ U ∧ Q.Spectra S ∧
    ∀ f ∈ Q.restricted U, FiniteTransportAt Z M E f

/-- Each generator can use a different refinement and different local data. -/
def differenceSpan (t : ℝ) (L : (A.site i).data.Level) (ω : P.Ω i) : Submodule ℂ L.Tests :=
  Submodule.span ℂ {f | ∃ (M : (A.site i).data.Level) (e : Refines L M),
    FiniteProductAt.{w,u,v,y,0} P i M (fun _ : Empty => 0) ⊤ (fun s => A.differenceAt i s M)
      (P.differenceForm i t M ω) (e.enlarge f)}

/-- Only instability after enlargement is required of a generator. -/
def stableSpan (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (t : ℝ) (L : (A.site i).data.Level) (ω : P.Ω i) : Submodule ℂ L.Tests :=
  Submodule.span ℂ {f | ∃ (M : (A.site i).data.Level) (e : Refines L M) (N : Model M),
    N.basis.stablyNull = N.basis.regularStableKernel ∧
    FiniteProductAt.{w,u,v,y,0} P i M N.stableRow N.unstable (fun s => A.stableAt i hq s M)
      (P.stableForm i hq t M ω) (e.enlarge f)}

variable {P i} {L : (A.site i).data.Level} {t : ℝ}

namespace Radii

variable (R : P.Radii)

theorem differenceSpan_le (hn : P.NullThrough (A.rank i)) (ht : 0 ≤ t)
    (ω : P.Ω i) (hω : R.height i ω = t) :
    P.differenceSpan i t L ω ≤ LinearMap.ker (P.differenceForm i t L ω) := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨M, e, V, W, B, _, _, _, _, _, _, _, ρ, Z, _, _, H, _, _, p, allowed, Q,
    hf, _, hloc, hs⟩
  change P.differenceSliceAt i t L f ω = 0
  rw [← P.differenceSliceAt_enlarge e]
  exact difference_on_products_of_finite Z R Q hs hn ht ω hω hloc _ hf

theorem stableSpan_le (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (hn : P.NullThrough (A.rank i)) (ht : 0 ≤ t) (ω : P.Ω i) (hω : R.height i ω = t) :
    P.stableSpan i hq t L ω ≤ LinearMap.ker (P.stableForm i hq t L ω) := by
  refine Submodule.span_le.mpr ?_
  rintro f ⟨M, e, N, hN, V, W, B, _, _, _, _, _, _, _, ρ, Z, _, _, H, _, _, p, allowed, Q,
    hf, hu, hloc, hs⟩
  change P.stableSliceAt i hq t L f ω = 0
  rw [← P.stableSliceAt_enlarge hq e]
  exact stable_on_products_of_finite Z R hq N hN Q hs hn ht ω hω hloc _ hf hu

def SpansUnstable (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) (t : ℝ) (N : Model L) : Prop :=
  ∀ ω, R.height i ω = t → N.unstable ≤ stableSpan.{w,u,v,y} P i hq t L ω

theorem SpansUnstable.vanishes {R : P.Radii} {hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit}
    {N : Model L} (h : R.SpansUnstable hq t N) (ht : 0 ≤ t) (hn : P.NullThrough (A.rank i)) :
    R.Vanishes hq t N := by
  intro f hf ω hω
  exact LinearMap.mem_ker.mp (R.stableSpan_le hq hn ht ω hω (h ω hω hf))

/-- Coverage on all auxiliary groups for the rank induction. -/
def AuxiliarySpans (B : ∀ i, A.Auxiliary i) : Prop :=
  ∀ i c j s, 0 ≤ s → SpansUnstable.{w,u,v,y} R (A.link i c).target_quasi s ((B i).model c j)

namespace AuxiliarySpans

variable {R} {B : ∀ i, A.Auxiliary i}

theorem step (h : R.AuxiliarySpans B) : R.AuxiliaryStep B :=
  fun i c j hn s hs => (h i c j s hs).vanishes hs hn

variable (h : R.AuxiliarySpans B) (ht : 0 ≤ t)
  (N : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → Model L)
  (hs : ∀ hq, R.SpansUnstable hq t (N hq))
  (f : L.Tests) (m : ∀ c, (A.link i c).Matching (extend L f))
  (hp : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    (A.site i).S.IsEllipticRelevant (A.site i).S.principal)
  (hi : ∀ c, IsSelf (A.site i).S c → (A.site i).S.iota c = 1)
  (hd : ¬ (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    ∀ ω, R.height i ω = t → f ∈ P.differenceSpan i t L ω)

def levels : R.StableLevels t L := h.step.levels ht N (fun hq => (hs hq).vanishes ht)

include hp hi hd in
theorem weighted_slice {Λ : Type*} (p : P.Ω i → Λ) (ω : Λ) :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * (h.levels ht N hs).sliceValue ht f m p ω d)
      (P.traceSlice i p ω t (extend L f)) :=
  h.step.weighted_slice ht N (fun hq => (hs hq).vanishes ht) f m hp hi
    (fun hq hn ν hν => LinearMap.mem_ker.mp (R.differenceSpan_le hn ht ν hν (hd hq ν hν))) p ω

include hp hi hd in
theorem weighted :
    HasSum (fun d => ((A.site i).S.iota d : ℂ) * (h.levels ht N hs).value ht f m d)
      (discreteAt (A.site i).data L t f) :=
  h.step.weighted ht N (fun hq => (hs hq).vanishes ht) f m hp hi
    (fun hq hn ν hν => LinearMap.mem_ker.mp (R.differenceSpan_le hn ht ν hν (hd hq ν hν)))

end AuxiliarySpans
end Radii
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
