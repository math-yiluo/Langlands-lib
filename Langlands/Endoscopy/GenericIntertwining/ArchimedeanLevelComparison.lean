import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelContinuation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation

/-! # Transfer of regular Whittaker comparisons through induction in stages -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory
  _root_.Topology Set

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {U : Subgroup G} {χ : U →* ℂˣ}

namespace WeylLift.MeromorphicFamily

/-- Smooth continuity extends a comparison on compact-finite inputs. -/
theorem ComparisonAt.of_compact_finite {P Q : ParabolicPair R} {w : WeylLift P Q}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x ν : P.ComplexDual}
    {N : w.MeromorphicFamily σ x} {c : ℂ}
    {Ω : Whittaker.functionals U χ (Ind P σ ν)}
    {Ω' : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))}
    (hσ : σ.IsUnitary) (hr : N.RegularAt ν)
    (ho : Continuous[P.smoothInductionTopology σ ν, inferInstance] Ω.val)
    (ht : Continuous[Q.smoothInductionTopology (w.act σ) (w.parameter ν), inferInstance] Ω'.val)
    (he : ∀ F ∈ kFiniteVectors (Ind P σ ν) R.maximalCompact, c * Ω'.val (N.op ν F) = Ω.val F) :
    N.ComparisonAt ν c Ω Ω' := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) (w.parameter ν)) :=
    Q.smoothInductionTopology (w.act σ) (w.parameter ν)
  refine ⟨hr, ?_⟩
  apply DFunLike.coe_injective
  apply (smoothPresentation σ ν hσ).ext_of_kFinite (ht.comp (SmoothContinuous.smul hr.continuous c)) ho
  intro F hF
  change Ω'.val ((c • N.op ν) F) = Ω.val F
  rw [Representation.IntertwiningMap.smul_apply, map_smul, smul_eq_mul, he F hF]

end WeylLift.MeromorphicFamily

variable {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi} {w : WeylLift Q S}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {x : Q.ComplexDual} {y : P.ComplexDual}
  [MeasurableSpace G] {a : JacquetCell U} {c : ℂ}
  {Λ : Module.Dual ℂ (Q.normalizedInductionSmooth σ x)}
  {Λ' : Module.Dual ℂ (S.normalizedInductionSmooth (w.act σ) (w.parameter x))}

namespace WeylLift.LevelAction

/-- Continue the outer integral on both sides with the inner exponent fixed. -/
theorem compare {J : w.Operator σ x} {F : refinedSource σ x y}
    {H : refinedSource (w.act σ) (w.parameter x) y}
    {Ψ : ∀ t : P.ComplexDual, Whittaker.functionals U χ (Ind (P.refinement Q)
      (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x t))}
    {Ψ' : ∀ t : P.ComplexDual, Whittaker.functionals U χ (Ind (P.refinement S)
      (P.refinementCoefficient S (w.act σ)) (P.parabolicRefinementParameter S (w.parameter x) t))}
    (h : LevelAction J F H) (hJ : ∀ f, c * Λ' (J f) = Λ f)
    (h₁ : RefinedJacquet a χ σ x Λ Ψ) (h₂ : RefinedJacquet a χ (w.act σ) (w.parameter x) Λ' Ψ') :
    c * (Ψ' y).val H = (Ψ y).val F := by
  obtain ⟨s, hs⟩ := h₁.chamber
  obtain ⟨t, ht⟩ := h₂.chamber
  obtain ⟨v, hv⟩ := P.nonempty_positiveConeTranslate (max s t)
  let p := fun z : ℂ => y + z • (v - y)
  have hp : ParameterLine p := ⟨_, _, rfl⟩
  let f := fun z => flatTransport (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)
    (P.parabolicRefinementParameter Q x (p z)) F
  let b := fun z => flatTransport (P.refinementCoefficient S (w.act σ))
    (P.parabolicRefinementParameter S (w.parameter x) y)
    (P.parabolicRefinementParameter S (w.parameter x) (p z)) H
  have hf := h₁.analytic p hp f (fun z k hk =>
    (flatTransport_compact _ _ _ F ⟨k, hk⟩).trans (flatTransport_compact _ _ _ F ⟨k, hk⟩).symm)
  have hb := h₂.analytic p hp b (fun z k hk =>
    (flatTransport_compact _ _ _ H ⟨k, hk⟩).trans (flatTransport_compact _ _ _ H ⟨k, hk⟩).symm)
  have e : c * (Ψ' (p 0)).val (b 0) = (Ψ (p 0)).val (f 0) := by
    have hl : AnalyticOnNhd ℂ (fun z => c * (Ψ' (p z)).val (b z)) univ :=
      analyticOnNhd_const.mul hb
    apply hl.eqOn_of_preconnected_of_eventuallyEq hf isPreconnected_univ (mem_univ (1 : ℂ)) _
      (mem_univ 0)
    have hv' : p 1 ∈ P.positiveConeTranslate (max s t) := by
      simpa only [p, one_smul, add_sub_cancel] using hv
    filter_upwards [((P.isOpen_positiveConeTranslate (max s t)).preimage hp.continuous).mem_nhds
      (show (1 : ℂ) ∈ p ⁻¹' P.positiveConeTranslate (max s t) from hv')] with z hz
    have hL := hs (p z) (fun i hi X hX => lt_of_le_of_lt (le_max_left s t) (hz i hi X hX))
    have hR := ht (p z) (fun i hi X hX => lt_of_le_of_lt (le_max_right s t) (hz i hi X hX))
    rw [← (hL (f z)).2, ← (hR (b z)).2, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with n
    have he : LevelAction J (f z) (b z) := h.flat (p z)
    rw [he, ← mul_assoc, hJ]
  let l (v : P.ComplexDual) := (Ψ' v).val (flatTransport (P.refinementCoefficient S (w.act σ))
    (P.parabolicRefinementParameter S (w.parameter x) y)
    (P.parabolicRefinementParameter S (w.parameter x) v) H)
  let r (v : P.ComplexDual) := (Ψ v).val (flatTransport (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q x y) (P.parabolicRefinementParameter Q x v) F)
  change c * l (p 0) = r (p 0) at e
  rw [show p 0 = y by simp [p]] at e
  simpa only [l, r, flatTransport_self] using e

end WeylLift.LevelAction

/-- The full Jacquet family and its heredity along a translated outer
chamber, with the given inner functional at the fixed inner exponent. -/
structure JacquetStages (a : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup) (x : Q.ComplexDual)
    (Λ : Module.Dual ℂ (Q.normalizedInductionSmooth σ x))
    (Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) z)) where
  cell : JacquetCell U
  functional : Module.Dual ℂ (P.refinementCoefficient Q σ).Space
  smooth : SmoothWhittaker cell χ (P.refinementCoefficient Q σ) functional
  entire : EntireJacquet cell χ (P.refinementCoefficient Q σ) functional Ω
  bound : ℝ
  outer : ∀ t ∈ P.positiveConeTranslate bound, Nonempty (HeredityData a χ σ x t Λ
    (Ω (P.parabolicRefinementParameter Q x t)).val)

theorem JacquetStages.refined [SFinite a.μ]
    {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) z)}
    (h : JacquetStages a χ σ x Λ Ω) :
    RefinedJacquet a χ σ x Λ (fun t => Ω (P.parabolicRefinementParameter Q x t)) :=
  RefinedJacquet.of_heredity h.entire h.bound h.outer

theorem JacquetStages.continuous
    {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) z)}
    (h : JacquetStages a χ σ x Λ Ω) (hσ : σ.IsUnitary) (z : (P.refinement Q).ComplexDual) :
    Continuous[(P.refinement Q).smoothInductionTopology (P.refinementCoefficient Q σ) z,
      inferInstance] (Ω z).val :=
  h.entire.continuous_of_one (fun _ => hσ _) z (h.smooth.continuous_eval z)

namespace WeylLift

variable {A : w.MeromorphicFamily σ x}
  {N : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind (P.refinement S) (P.refinementCoefficient S (w.act σ)) z)}

omit [MeasurableSpace G] in
private theorem target_value (Ω' : ∀ z, Whittaker.functionals U χ
    (Ind (P.refinement S) (P.refinementCoefficient S (w.act σ)) z)) (H : w.refinedTarget σ x y) :
    (Ω' (w.ambient.parameter (P.parabolicRefinementParameter Q x y))).val H =
      (Ω' (P.parabolicRefinementParameter S (w.parameter x) y)).val (w.targetSection σ x y H) := by
  have aux (u v : (P.refinement S).ComplexDual) (h : u = v)
      (F : (P.refinement S).normalizedInductionSmooth (P.refinementCoefficient S (w.act σ)) u) :
      (Ω' u).val F = (Ω' v).val ⟨F.val, by rw [← h]; exact F.property⟩ := by subst v; rfl
  exact aux _ _ (w.ambient_parameter x y) H

/-- A regular comparison in a zero Levi yields the comparison of the ambient
operator from continued level identities and the two outer Jacquet formulas. -/
theorem OnLevels.comparison (h : OnLevels A N) (hσ : σ.IsUnitary)
    (hx : x ∈ A.regular) (hy : P.parabolicRefinementParameter Q x y ∈ N.regular)
    (hr : N.RegularAt (P.parabolicRefinementParameter Q x y))
    (hJ : ∀ f, c * Λ' (A.op x f) = Λ f)
    (h₁ : RefinedJacquet a χ σ x Λ (fun t => Ω (P.parabolicRefinementParameter Q x t)))
    (h₂ : RefinedJacquet a χ (w.act σ) (w.parameter x) Λ'
      (fun t => Ω' (P.parabolicRefinementParameter S (w.parameter x) t)))
    (ho : ∀ z, Continuous[(P.refinement Q).smoothInductionTopology (P.refinementCoefficient Q σ) z,
      inferInstance] (Ω z).val)
    (ht : ∀ z, Continuous[(P.refinement S).smoothInductionTopology
      (P.refinementCoefficient S (w.act σ)) z, inferInstance] (Ω' z).val) :
    N.ComparisonAt (P.parabolicRefinementParameter Q x y) c
      (Ω (P.parabolicRefinementParameter Q x y))
      (Ω' (w.ambient.parameter (P.parabolicRefinementParameter Q x y))) := by
  have hu : (P.refinementCoefficient Q σ).IsUnitary := fun m => hσ _
  refine MeromorphicFamily.ComparisonAt.of_compact_finite hu hr (ho _) (ht _) ?_
  intro F hF
  exact (congrArg (c * ·) (target_value Ω' (w := w) (x := x) (y := y)
    (N.op _ F))).trans ((h.specialize hx hy hF).compare hJ h₁ h₂)

theorem OnLevels.comparison_of_stages [SFinite a.μ] {V : Subgroup P.zeroLeviSubgroup}
    {ψ : V →* ℂˣ} {L : Whittaker.functionals V ψ (Ind Q σ x)}
    {L' : Whittaker.functionals V ψ (Ind S (w.act σ) (w.parameter x))}
    (h : OnLevels A N) (hσ : σ.IsUnitary)
    (hx : x ∈ A.regular) (hy : P.parabolicRefinementParameter Q x y ∈ N.regular)
    (hr : N.RegularAt (P.parabolicRefinementParameter Q x y)) (hA : A.ComparisonAt x c L L')
    (h₁ : JacquetStages a χ σ x L.val Ω)
    (h₂ : JacquetStages a χ (w.act σ) (w.parameter x) L'.val Ω') :
    N.ComparisonAt (P.parabolicRefinementParameter Q x y) c
      (Ω (P.parabolicRefinementParameter Q x y))
      (Ω' (w.ambient.parameter (P.parabolicRefinementParameter Q x y))) :=
  h.comparison hσ hx hy hr hA.eval h₁.refined h₂.refined (h₁.continuous hσ)
    (h₂.continuous (w.act_unitary hσ))

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
