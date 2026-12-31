import Langlands.Endoscopy.EllipticSL2.MixedProductTrace
import Langlands.Endoscopy.EllipticSL2.RealHalfTrace

/-! # Trace criteria for mixed products of orbital integrals -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

def halfTrace (v : Row d W) : K := v.val.val.val.re

theorem halfTrace_eq_iff [Fact (¬ IsSquare d)] (v w : Row d W) :
    halfTrace v = halfTrace w ↔ v.val = w.val ∨ v.val = w.val⁻¹ := by
  rw [← torusTrace_eq_iff, torusTrace, torusTrace, trace_embed, trace_embed,
    mul_right_inj' (two_ne_zero : (2 : K) ≠ 0)]
  rfl

theorem finiteTrace_localize {v w : Row d W} (h : halfTrace v = halfTrace w) :
    finiteTrace (localize v) = finiteTrace (localize w) := by
  funext i
  simp only [finiteTrace, torusTrace, trace_embed]
  exact congrArg (fun x => 2 * algebraMap K (FiniteCompletion K i.val) x) h

variable [Fintype I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  (N : Choices d S) (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))

theorem groupRows_factorsThrough (y : Source I S) :
    Function.FactorsThrough (groupRows r N a t μ dt W y) halfTrace := by
  intro v w h
  rw [groupRows_eq]
  refine congrArg₂ (· * ·) (finiteTransfer_factorsThrough N y.2 (finiteTrace_localize h)) ?_
  exact Finset.prod_congr rfl fun i _ =>
    testTransfer_eq_of_re_eq (μ i) (dt i) (realLambda (a i)) (t i) (y.1 i)
      (congrArg (embedding r i) h)

theorem groupRows_sum_eq {b b' : Row d W →₀ ℂ}
    (hb : b.mapDomain halfTrace = b'.mapDomain halfTrace) (y : Source I S) :
    Finsupp.linearCombination ℂ (groupRows r N a t μ dt W y) b =
      Finsupp.linearCombination ℂ (groupRows r N a t μ dt W y) b' :=
  sum_eq_of_mapDomain halfTrace _ (groupRows_factorsThrough r N a t μ dt) hb y

variable {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) {b b' : Row d W →₀ ℂ} {p p' : J → (I → Bool) → LocalRow d W →₀ ℂ}

section Sufficiency
variable [DecidableEq I] [Fintype J]

theorem orbitalExpansion_eq_of_trace (hb : b.mapDomain halfTrace = b'.mapDomain halfTrace)
    (hp : ∀ j e, (p j e).mapDomain finiteTrace = (p' j e).mapDomain finiteTrace) :
    orbitalExpansion r b N a t μ dt hz A p = orbitalExpansion r b' N a t μ dt hz A p' := by
  funext y
  refine congrArg₂ (· + ·) (groupRows_sum_eq r N a t μ dt hb y) ?_
  apply congrArg (fun P => orbitalSum hz A P y.1)
  exact funext fun j => funext fun e => congrFun ((transferredMass_eq_iff N).mpr (hp j e)) y.2

end Sufficiency

variable [Nonempty I] [∀ i, (dt i).IsHaarMeasure]

theorem isolate_halfTrace (s : Finset (Row d W)) (v : Row d W) :
    ∃ y : Source I S, groupRows r N a t μ dt W y v = 1 ∧
      (∀ w ∈ s, halfTrace w ≠ halfTrace v → groupRows r N a t μ dt W y w = 0) ∧
      ∀ j i e, (A j i e).orbit (y.1 i) = 0 := by
  classical
  choose f hf hzero hcentral using fun i =>
    exists_halfTrace_separator (μ i) (dt i) (t i) (a i) (realPart r v i)
      (realPart_regular r v i) (s.image fun w => (realPart r w i).val.val.re)
  obtain ⟨g, hg, _⟩ := isolate_finiteTrace N ∅ (localize v)
  have he (w : Row d W) : groupRows r N a t μ dt W (f, g) w =
      finiteValue (finiteTransfer N g) (localize w).val *
        ∏ i, (realTransfer (a i) (μ i) (dt i) (t i) (f i)).val (realPart r w i) :=
    congrFun (congrFun (groupRows_eq r N a t μ dt (W := W)) (f, g)) w
  refine ⟨(f, g), ?_, ?_, fun j i e => hcentral i (A j i e)⟩
  · rw [he, hg, Finset.prod_eq_one (fun i _ => hf i), one_mul]
  · intro w hw hn
    let i := Classical.choice ‹Nonempty I›
    rw [he]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (hzero i (realPart r w i) (Finset.mem_image_of_mem _ hw)
        fun h => hn ((embedding r i).injective h)))

variable [DecidableEq I] [Fintype J] (hinj : Function.Injective z)

include hinj in
theorem orbitalExpansion_eq_iff :
    orbitalExpansion r b N a t μ dt hz A p = orbitalExpansion r b' N a t μ dt hz A p' ↔
      b.mapDomain halfTrace = b'.mapDomain halfTrace ∧
        ∀ j e, (p j e).mapDomain finiteTrace = (p' j e).mapDomain finiteTrace := by
  constructor
  · intro h
    have hb : b.mapDomain halfTrace = b'.mapDomain halfTrace := by
      refine mapDomain_eq_of_separation halfTrace _ (groupRows_factorsThrough r N a t μ dt)
        (fun y => ∀ j i e, (A j i e).orbit (y.1 i) = 0)
        (isolate_halfTrace r N a t μ dt hz A) ?_
      intro y hy
      have hz' (q : J → (I → Bool) → ℂ) : orbitalSum hz A q y.1 = 0 := by
        let i := Classical.choice ‹Nonempty I›
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun e _ =>
          mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (hy j i (e i)))
      simpa only [orbitalExpansion, hz', add_zero] using congrFun h y
    refine ⟨hb, fun j e => (transferredMass_eq_iff N).mp ?_⟩
    funext g
    have hs : (fun j e => transferredMass N (p j e) g) = fun j e => transferredMass N (p' j e) g := by
      apply orbitalSum_injective hz A hinj
      funext f
      have h' := congrFun h (f, g)
      rw [orbitalExpansion, orbitalExpansion, groupRows_sum_eq r N a t μ dt hb] at h'
      exact add_left_cancel h'
    exact congrFun (congrFun hs j) e
  · rintro ⟨hb, hp⟩
    exact orbitalExpansion_eq_of_trace r N a t μ dt hz A hb hp

variable [Fintype H] [DecidableEq J] (π : H → J) (c : H → LocalRow d W →₀ ℂ)

/-- Calibration after adding the coefficients on each finite trace fibre. -/
def TraceCalibration (p : J → (I → Bool) → LocalRow d W →₀ ℂ) : Prop :=
  ∃ p₀, CalibratedOrbits r a t μ dt π hz A p₀ c ∧
    ∀ j e, (p j e).mapDomain finiteTrace = (p₀ j e).mapDomain finiteTrace

include hinj in
theorem orbitalExpansion_eq_transfer_iff :
    orbitalExpansion r b N a t μ dt hz A p = expansion r π c b' z ∘ transferPair r N a t μ dt ↔
      b.mapDomain halfTrace = b'.mapDomain halfTrace ∧ TraceCalibration r a t μ dt hz A π c p := by
  obtain ⟨p₀, hp, hu⟩ := existsUnique_calibratedOrbits r a t μ dt π c hz A
  rw [← orbitalExpansion_eq_transfer r π c b' N a t μ dt hz A p₀ hp,
    orbitalExpansion_eq_iff r N a t μ dt hz A hinj]
  refine and_congr Iff.rfl ?_
  constructor
  · intro he
    exact ⟨p₀, hp, he⟩
  · rintro ⟨p₁, h₁, he⟩
    rwa [hu p₁ h₁] at he

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
