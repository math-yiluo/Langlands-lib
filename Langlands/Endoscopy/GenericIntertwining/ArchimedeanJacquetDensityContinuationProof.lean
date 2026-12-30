import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetDensityContinuationStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetDensityProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterDecay
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylHolomorphic

/-! # Projecting a variable Jacquet density onto the convergent forms -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module

universe u v b

namespace DensityContinuation

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {U : Subgroup G}
  (c : JacquetCell U) (χ : U →* ℂˣ) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
  (t : ℝ)

private theorem add_integrand (η θ : Dual ℂ σ.Space) {y : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ y) :
    integrand c χ (η + θ) F = fun n => integrand c χ η F n + integrand c χ θ F n := by
  funext n
  simp only [integrand, LinearMap.add_apply, add_mul]

private theorem smul_integrand (z : ℂ) (η : Dual ℂ σ.Space) {y : P.ComplexDual}
    (F : P.normalizedInductionSmooth σ y) :
    integrand c χ (z • η) F = fun n => z * integrand c χ η F n := by
  funext n
  simp only [integrand, LinearMap.smul_apply, smul_eq_mul, mul_assoc]

private def convergent : Submodule ℂ (Dual ℂ σ.Space) where
  carrier := {η | ∀ y ∈ P.positiveConeTranslate t, ∀ F : P.normalizedInductionSmooth σ y,
    Integrable (integrand c χ η F) c.μ}
  zero_mem' := by
    intro y _ F
    rw [show integrand c χ (0 : Dual ℂ σ.Space) F = fun _ => 0 by
      funext n
      simp [integrand]]
    simp
  add_mem' := by
    intro η θ hη hθ y hy F
    rw [add_integrand]
    exact (hη y hy F).add (hθ y hy F)
  smul_mem' := by
    intro z η hη y hy F
    rw [smul_integrand]
    exact (hη y hy F).const_mul z

private theorem projected (A : Dual ℂ σ.Space →ₗ[ℂ] Dual ℂ σ.Space)
    (hA : ∀ η, A η ∈ convergent c χ σ t)
    (F : P.normalizedInductionSmooth σ 0) (K : P.ComplexDual → Dual ℂ σ.Space)
    (hK : K ∈ Submodule.span ℂ {f : P.ComplexDual → Dual ℂ σ.Space |
      ∃ (a : P.ComplexDual → ℂ) (η : Dual ℂ σ.Space),
        Differentiable ℂ a ∧ f = fun y => a y • η}) :
    ∃ J : P.ComplexDual → ℂ, (∀ p : ℂ → P.ComplexDual, ParameterLine p →
      AnalyticOnNhd ℂ (J ∘ p) (p ⁻¹' P.positiveConeTranslate t)) ∧
      ∀ y ∈ P.positiveConeTranslate t,
        J y = ∫ n, integrand c χ (A (K y)) (flatTransport σ 0 y F) n ∂c.μ := by
  induction hK using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, η, ha, rfl⟩ := hf
    refine ⟨fun y => a y * ∫ n, integrand c χ (A η) (flatTransport σ 0 y F) n ∂c.μ, ?_, ?_⟩
    · intro p hp
      have ho := (P.isOpen_positiveConeTranslate t).preimage hp.continuous
      have hd : Differentiable ℂ p := by
        obtain ⟨x, d, rfl⟩ := hp
        fun_prop
      obtain ⟨x, d, rfl⟩ := hp
      have hf : Flat σ (fun z => x + z • d) (fun z => flatTransport σ 0 (x + z • d) F) := by
        intro z k hk
        exact (flatTransport_compact σ 0 _ F ⟨k,hk⟩).trans
          (flatTransport_compact σ 0 _ F ⟨k,hk⟩).symm
      intro z hz
      exact ((ha.comp hd).analyticAt z).mul
        (hf.analytic_jacquet (c := c) (χ := χ) (ω := A η) ho
          (fun w hw => hA η _ hw _) z hz)
    · intro y _
      rw [map_smul, smul_integrand, integral_const_mul]
  | zero =>
    refine ⟨fun _ => 0, fun _ _ _ _ => analyticAt_const, ?_⟩
    intro y _
    simp [integrand]
  | add f g _ _ ihf ihg =>
    obtain ⟨J,hJ,eJ⟩ := ihf
    obtain ⟨D,hD,eD⟩ := ihg
    refine ⟨fun y => J y + D y, fun p hp => (hJ p hp).add (hD p hp), ?_⟩
    intro y hy
    change J y + D y = _
    rw [Pi.add_apply, map_add, add_integrand, integral_add (hA (f y) y hy _)
      (hA (g y) y hy _), eJ y hy, eD y hy]
  | smul a f _ ih =>
    obtain ⟨J,hJ,eJ⟩ := ih
    refine ⟨fun y => a * J y, fun p hp z hz => analyticAt_const.mul (hJ p hp z hz), ?_⟩
    intro y hy
    change a * J y = _
    rw [Pi.smul_apply, map_smul, smul_integrand, integral_const_mul, eJ y hy]

end DensityContinuation

open DensityContinuation

theorem jacquetDensityContinuation : JacquetDensityContinuation.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ σ ω s t j L hc ht hL hw
  obtain ⟨K,hK,r,hr⟩ := hL
  let H := convergent c χ σ t
  obtain ⟨D,hD⟩ := H.exists_isCompl
  intro F
  obtain ⟨J,hJ,eJ⟩ := projected c χ σ t (H.projection D hD)
    (Submodule.projection_apply_mem hD) F (fun y => K y 1) hK
  obtain ⟨b,hb⟩ := exists_cone_sub (-P.determinantShift j) t
  refine ⟨J, hJ, max r b, ?_⟩
  intro x hx
  let y := x.val + P.determinantShift j
  have hy : y ∈ P.positiveConeTranslate t := by
    rw [show y = x.val - -P.determinantShift j from (sub_neg_eq_add _ _).symm]
    exact hb _ fun α hα T hT => (le_max_right r b).trans_lt (hx α hα T hT)
  obtain ⟨hweak,hcont,hmem,hi⟩ := hr x
    (fun α hα T hT => (le_max_left r b).trans_lt (hx α hα T hT))
  have hrig := jacquetDensityRigidity B P c χ σ y (K y) hc hweak (fun f => (hi f).1)
    (fun u f => (hi _).2.symm.trans ((hw x u f).trans (congrArg _ (hi f).2)))
  have hconv : K y 1 ∈ H := by
    by_cases hn : ∃ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, K y 1 v ≠ 0
    · exact ht _ ⟨hcont, hn, hrig.2⟩ hmem
    · push Not at hn
      intro z _ f
      have he : integrand c χ (K y 1) f = 0 := by
        funext n
        simp only [integrand, hn _ (smooth_eval f _), zero_mul, Pi.zero_apply]
      rw [he]
      exact integrable_zero _ _ _
  rw [eJ y hy, Submodule.projection_apply_of_mem_left hD hconv, (hi _).2]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun n =>
    congrArg (· * (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹)
      (hrig.1 n _ (smooth_eval (flatTransport σ 0 y F) _)).symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
