import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterGrowth
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSmooth
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRegularity
import Langlands.Analysis.HolomorphicFamilyBarrelledBounds

/-! # Holomorphic pairings with translated flat sections -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Analysis.HolomorphicFamily Filter Metric Set
open scoped _root_.Topology
open private slope_limit from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRegularity

universe u v b

section Pairing

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [BarrelledSpace ℂ E]

/-- A weakly entire family of continuous forms admits one bound on the disk,
including when tested on a weakly holomorphic vector family. -/
theorem moving_pairing {T : ℂ → E →ₗ[ℂ] ℂ} (hc : ∀ z, Continuous (T z))
    (ht : ∀ v, Differentiable ℂ (fun z => T z v)) :
    ∃ p : Seminorm ℂ E, Continuous p ∧ ∀ f : ℂ → E,
      (∀ l : E →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => l (f z)) (ball 0 2)) →
      DifferentiableOn ℂ (fun z => T z (f z)) (ball 0 2) ∧
        ∀ z ∈ ball (0 : ℂ) 2, ‖T z (f z)‖ ≤ p (f z) := by
  obtain ⟨p, hp, hb⟩ := exists_continuous_seminorm_bound_of_isCompact
    (L := T) (isCompact_closedBall (0 : ℂ) 2) (fun z _ => hc z)
    (fun v => (ht v).continuous.continuousOn)
  refine ⟨p, hp, fun f hf => ⟨fun a ha => ?_, fun z hz => hb z (ball_subset_closedBall hz) _⟩⟩
  obtain ⟨v, hv⟩ := slope_limit isOpen_ball ha f hf
  let q := fun z : ℂ => (z - a)⁻¹ • (f z - f a)
  have hq : Tendsto (fun z => p (q z - v)) (𝓝[≠] a) (𝓝 0) := by
    simpa only [sub_self, map_zero, Function.comp_def, q] using
      (hp.tendsto (v - v)).comp (hv.sub (tendsto_const_nhds (x := v)))
  have h₀ : Tendsto (fun z => T z (q z - v)) (𝓝[≠] a) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hq
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ha)] with z hz
    exact hb z (ball_subset_closedBall hz) _
  have hv' := ((ht v a).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  have ht' := (ht (f a) a).hasDerivAt.tendsto_slope
  suffices HasDerivAt (fun z => T z (f z)) (0 + T a v + deriv (fun z => T z (f a)) a) a from
    this.differentiableAt.differentiableWithinAt
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((h₀.add hv').add ht').congr' (Eventually.of_forall fun z => ?_)
  simp only [slope_def_module, q, map_sub, map_smul, sub_add_cancel, smul_eq_mul]
  ring

end Pairing

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R}

/-- Pull translation of a flat section back to the fiber over the origin of the line. -/
def flatOrbit (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (p : ℂ → P.ComplexDual)
    (f : ∀ z, P.normalizedInductionSmooth σ (p z)) (g : G) (z : ℂ) :
    P.normalizedInductionSmooth σ (p 0) :=
  flatTransport σ (p z) (p 0) (Ind P σ (p z) g⁻¹ (f z))

/-- Weak holomorphy and moderate growth with a common degree for all flat sections. -/
def ModerateFlatAction (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (p : ℂ → P.ComplexDual) : Prop :=
  ∀ r : Seminorm ℂ (P.normalizedInductionSmooth σ (p 0)), Continuous r → ∃ m : ℕ,
    ∀ f : ∀ z, P.normalizedInductionSmooth σ (p z), Flat σ p f →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G,
      (∀ l : P.normalizedInductionSmooth σ (p 0) →L[ℂ] ℂ,
        DifferentiableOn ℂ (fun z => l (flatOrbit σ p f g z)) (ball 0 2)) ∧
      ∀ z ∈ ball (0 : ℂ) 2, r (flatOrbit σ p f g z) ≤ R.algebraicScale g ^ m * C

variable {Q : ParabolicPair P.zeroLevi} {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
  [MeasurableSpace G] {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ}
  {a : JacquetCell V} {ω : Module.Dual ℂ σ.Space}
  {L : ∀ t, Whittaker.functionals V ψ (Ind Q σ t)}

set_option maxHeartbeats 800000 in
theorem EntireJacquet.polynomial_of_action (hL : EntireJacquet a ψ σ ω L)
    (hu : σ.IsUnitary) (hs : SmoothWhittaker a ψ σ ω) (x : Q.ComplexDual)
    (h : ∀ q : ℂ → (P.refinement Q).ComplexDual, ParameterLine q →
      ModerateFlatAction (P.refinementCoefficient Q σ) q) : PolynomialInnerEvaluations x L := by
  intro δ
  let p := fun z : ℂ => x + z • δ
  have hp : ParameterLine p := ⟨x, δ, rfl⟩
  let q := fun z => P.parabolicRefinementParameter Q (p z) 0
  let τ := P.refinementCoefficient Q σ
  have hτ : τ.IsUnitary := WeylLift.refinement_unitary hu
  let := (P.refinement Q).isUniformAddGroup_smoothInduction τ (q 0)
  let := (P.refinement Q).completeSpace_smoothInduction τ (q 0) hτ
  let := (P.refinement Q).continuousSMul_smoothInduction τ (q 0)
  let := Wall.polynormable_smooth τ (q 0)
  let := Wall.baire_smooth τ (q 0) hτ
  let T := fun z => ((L (p z)).val.comp (flatTransport σ (p 0) (p z)).toLinearMap).comp
    (ParabolicPair.levelSection σ (p 0) 0 1)
  have hc (z) : Continuous (T z) :=
    ((hL.continuous_of_one hu (p z) (hs.continuous_eval _)).comp
      (continuous_flatTransport σ (p 0) (p z) hu)).comp
      ((continuous_levelSection hu (p 0) 0).comp (continuous_const.prodMk continuous_id))
  have ht (F) : Differentiable ℂ (fun z => T z F) := by
    let H := ParabolicPair.levelSection σ (p 0) 0 1 F
    exact fun z => (hL.analytic p hp _ (flatTransport_flat p H) z (mem_univ _)).differentiableAt
  obtain ⟨r, hr, hb⟩ := moving_pairing hc ht
  obtain ⟨m, hm⟩ := h q (hp.refineInner 0) r hr
  refine ⟨m, fun f hf => ?_⟩
  obtain ⟨C, hC, hF⟩ := hm f hf
  refine ⟨C, hC, fun g => ?_⟩
  let F := flatOrbit τ q f g
  have he (z) : (L (p z)).val (ParabolicPair.levelSection σ (p z) 0 g (f z)) = T z (F z) := by
    apply congrArg (L (p z)).val
    have e := WeylLift.level_flat (F z) (p z) 0 1
    simp only [Subgroup.coe_one] at e
    change _ = flatTransport σ (p 0) (p z) (ParabolicPair.levelSection σ (p 0) 0 1 (F z))
    rw [← e]
    simp only [F, flatOrbit, τ, q, flatTransport_trans, flatTransport_self]
    apply Subtype.ext
    funext j
    simp only [ParabolicPair.levelSection_apply, Ind, ParabolicPair.normalizedInductionTranslation_apply,
      inv_inv, one_mul]
    rfl
  obtain ⟨hd, hn⟩ := hb F (hF g).1
  refine ⟨hd.congr (fun z _ => he z), fun z hz => ?_⟩
  exact (congrArg norm (he z)).le.trans ((hn z hz).trans ((hF g).2 z hz))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
