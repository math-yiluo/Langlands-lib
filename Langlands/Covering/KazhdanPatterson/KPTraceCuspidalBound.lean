import Langlands.Covering.CentralCoverNormOneCuspidalFamilyRapidDecay
import Langlands.Analysis.HilbertSchmidtEvaluationProof
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Hilbert–Schmidt operators with smooth cuspidal image on a central cover -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
universe u v w z
open MeasureTheory
open scoped BoundedContinuousFunction

namespace Langlands.Analysis.OperatorIdeals
variable {X : Type w} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Individual bounded continuous representatives suffice for the uniform
Hilbert–Schmidt evaluation criterion on a finite full-support measure. -/
theorem isHilbertSchmidt_of_bounded_representatives (T : H →L[ℂ] Lp ℂ 2 ν)
    (hT : ∀ x, ∃ f : X → ℂ, Continuous f ∧ (T x : X → ℂ) =ᵐ[ν] f ∧ ∃ C : ℝ, ∀ q, ‖f q‖ ≤ C) :
    IsHilbertSchmidt T := by
  let j : (X →ᵇ ℂ) →L[ℂ] Lp ℂ 2 ν := BoundedContinuousFunction.toLp 2 ν ℂ
  have hj : Function.Injective j := BoundedContinuousFunction.toLp_injective ν
  have hl (x : H) : ∃ f : X →ᵇ ℂ, j f = T x := by
    obtain ⟨f, hf, he, C, hC⟩ := hT x
    let b := BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC
    exact ⟨b, Lp.ext ((BoundedContinuousFunction.coeFn_toLp 2 ν ℂ b).trans he.symm)⟩
  choose a ha using hl
  let A : H →ₗ[ℂ] (X →ᵇ ℂ) :=
    { toFun := a
      map_add' := fun x y => hj (by rw [ha, map_add, map_add, ha, ha])
      map_smul' := fun c x => hj (by simp only [RingHom.id_apply, ha, map_smul]) }
  have hclosed : IsClosed (A.graph : Set (H × (X →ᵇ ℂ))) := by
    have he : (A.graph : Set (H × (X →ᵇ ℂ))) = {p | T p.1 = j p.2} := by
      ext p
      change p.2 = a p.1 ↔ T p.1 = j p.2
      rw [← ha, hj.eq_iff, eq_comm]
    rw [he]
    exact isClosed_eq (T.continuous.comp continuous_fst) (j.continuous.comp continuous_snd)
  let B : H →L[ℂ] (X →ᵇ ℂ) := ⟨A, A.continuous_of_isClosed_graph hclosed⟩
  let k := fun q : X => (BoundedContinuousFunction.evalCLM ℂ q) ∘L B
  apply (hilbertSchmidtUniformEvaluation.{z,w,0} H X ν T k ‖B‖ (norm_nonneg _) ?_ ?_).1
  · intro x
    rw [← ha x]
    exact BoundedContinuousFunction.coeFn_toLp 2 ν ℂ (a x)
  · exact Filter.Eventually.of_forall fun q => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      fun x => ((B x).norm_coe_le_norm q).trans (B.le_opNorm x)
end Langlands.Analysis.OperatorIdeals

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj ContDiff Manifold NNReal Pointwise
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Covering.CentralCover
open Langlands.GroupScheme Langlands.Global Langlands.Automorphic.GroupSchemeFunctions
  Langlands.LinearAlgebra.RationalSpan Langlands.Analysis.OperatorIdeals
open AdelicGroupPoints AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors
  RepresentationGrowth WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  {d N : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs) (ρ : MatrixRepresentation G (Fin N))
  {X : Type w} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The output vectors have continuous representatives whose pullbacks are
smooth and cuspidal with a common height exponent for all derivatives of each vector. -/
def HasSmoothCuspidalImage (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ)
    (q : E → X) (T : H →L[ℂ] Lp ℂ 2 ν) : Prop :=
  ∀ x, ∃ f : X → ℂ, Continuous f ∧ (T x : X → ℂ) =ᵐ[ν] f ∧
    ∃ hf : IsSmoothFunction π (f ∘ q), lifts.IsCuspidalAlong P.top (f ∘ q) ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ s : List (smoothModel F d), ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
        ‖coverEnvelopingValue hc hf (adelicDirectionalWordEnveloping hs s) y‖ ≤
          C * adelicHeight F G ρ (π y) ^ R

/-- On a quotient covered by the norm-one group, smooth cuspidal image
with derivative bounds implies the Hilbert–Schmidt property. -/
theorem exists_cuspidalImage_hilbertSchmidt (hπ : IsFiniteCentralCovering π)
    (hσ : IsRationalLift π σ) (hG : IsConnectedReductive G) (hN : 0 < N)
    (q : E → X) (hq : ∀ a y, q (σ a * y) = q y)
    (hn : ∀ u, ∃ y, π y ∈ normOneSubgroup F G ∧ q y = u) :
    ∃ (P : StandardParabolicFamily F G) (lifts : CoverStandardRadicalLifts P π σ),
      ∀ T : H →L[ℂ] Lp ℂ 2 ν, HasSmoothCuspidalImage hs hc ρ P lifts q T → IsHilbertSchmidt T := by
  obtain ⟨P, lifts, S, _, hrep, hdec⟩ :=
    coverNormOneCuspidalFamilyRapidDecay.{u,v,0} hs hc ρ hπ hσ hG hN
  refine ⟨P, lifts, fun T ht => isHilbertSchmidt_of_bounded_representatives T ?_⟩
  intro x
  obtain ⟨f, hf, he, hsm, hcus, R, hR, hbound⟩ := ht x
  obtain ⟨L, hL, hfix⟩ := hsm.2.2
  have hi : IsLeftInvariantUnder σ.range (f ∘ q) := by
    rintro _ ⟨a, rfl⟩ y
    simp only [Function.comp_apply, hq]
  obtain ⟨C, _, hC⟩ := hdec L hL Unit (fun _ => f ∘ q) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => hsm) (fun _ => hi) (fun _ => hfix) (fun _ => hcus)
    R hR (fun s => by
      obtain ⟨B, hB, hd⟩ := hbound s
      exact ⟨B, hB, fun _ y => by simpa only [mul_one] using hd y⟩) 0
  refine ⟨f, hf, he, C, fun a => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hn a
  obtain ⟨b, hb⟩ := hrep y hy
  simpa only [Function.comp_apply, hq, pow_zero, mul_one] using hC () _ hb
end Langlands.Covering.CentralCover
