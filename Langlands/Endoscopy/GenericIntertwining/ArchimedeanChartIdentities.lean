import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentContinuation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChartRegularity

/-! Composition, scalar relations and regularity for either sign of representative. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive
open scoped _root_.Topology

section Charts
variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
  {c : Component H G} {E V U : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup U] [NormedSpace ℂ U]
  {W : Submodule ℂ (H → E)} {Y : Submodule ℂ (H → V)} {Z : Submodule ℂ (H → U)}
  {D : Option (E →L[ℂ] E)} {D' : Option (V →L[ℂ] V)} {D'' : Option (U →L[ℂ] U)}

/-- The special map acts on the same input chart for a positive sign and
on the opposite input chart for a negative sign. -/
def ActsOnCharts (c : Component H G) (s : Bool) (T : W →ₗ[ℂ] Y)
    (N : c.full W D →ₗ[ℂ] c.full Y D') : Prop :=
  ∀ F b, c.res Y D' b (N F) = T (c.res W D (b ^^ s) F)

namespace ActsOnCharts
variable {s t : Bool} {T T' : W →ₗ[ℂ] Y} {S : Y →ₗ[ℂ] Z}
  {N N' : c.full W D →ₗ[ℂ] c.full Y D'} {M : c.full Y D' →ₗ[ℂ] c.full Z D''}

theorem one (c : Component H G) (W : Submodule ℂ (H → E)) (D : Option (E →L[ℂ] E)) :
    c.ActsOnCharts false (LinearMap.id : W →ₗ[ℂ] W) (LinearMap.id : c.full W D →ₗ[ℂ] c.full W D) := by
  intro F b
  cases b <;> rfl

theorem comp (hM : c.ActsOnCharts t S M) (hN : c.ActsOnCharts s T N) :
    c.ActsOnCharts (s ^^ t) (S.comp T) (M.comp N) := by
  intro F b
  rw [LinearMap.comp_apply, hM, hN, LinearMap.comp_apply]
  cases b <;> cases s <;> cases t <;> rfl

theorem smul (h : c.ActsOnCharts s T N) (z : ℂ) : c.ActsOnCharts s (z • T) (z • N) := by
  intro F b
  rw [LinearMap.smul_apply, map_smul, h, LinearMap.smul_apply]

theorem add (h : c.ActsOnCharts s T N) (h' : c.ActsOnCharts s T' N') :
    c.ActsOnCharts s (T + T') (N + N') := by
  intro F b
  rw [LinearMap.add_apply, map_add, h, h', LinearMap.add_apply]

theorem congr (h : c.ActsOnCharts s T N) (h' : c.ActsOnCharts s T' N') (he : T = T') :
    N = N' := by
  apply LinearMap.ext
  intro F
  apply c.ext
  intro b
  rw [h, h', he]

theorem eq_iff (h : c.ActsOnCharts s T N) (h' : c.ActsOnCharts s T' N')
    (hr : ∀ A ∈ D, c.Reflection W A) : N = N' ↔ T = T' := by
  refine ⟨fun he => ?_, h.congr h'⟩
  have hu : Function.Surjective (c.res W D false) := by
    cases D with
    | none =>
      intro f
      exact ⟨(c.independent W).symm (fun _ => f),
        congrFun ((c.independent W).apply_symm_apply (fun _ => f)) false⟩
    | some A => exact (c.stable (hr A rfl)).surjective
  apply LinearMap.ext
  intro f
  obtain ⟨F,rfl⟩ := hu f
  have hx : (s ^^ s) = false := by cases s <;> rfl
  have eq := h F s
  rw [he, h' F s, hx] at eq
  exact eq.symm

/-- In a graph model the sign may be absorbed in the reflected source action. -/
theorem absorb {A : E →L[ℂ] E} {N : c.full W (some A) →ₗ[ℂ] c.full Y D'}
    (h : c.ActsOnCharts true T N) (a : c.Reflection W A) :
    c.ActsOnCharts false (T.comp a.twist) N := by
  intro F b
  rw [h, LinearMap.comp_apply, ← a.res_twist]
  cases b <;> rfl

theorem product_iff {R : W →ₗ[ℂ] Z} {L : c.full W D →ₗ[ℂ] c.full Z D''}
    (hM : c.ActsOnCharts t S M) (hN : c.ActsOnCharts s T N)
    (hL : c.ActsOnCharts (s ^^ t) R L) (hr : ∀ A ∈ D, c.Reflection W A) (z : ℂ) :
    M.comp N = z • L ↔ S.comp T = z • R :=
  (hM.comp hN).eq_iff (hL.smul z) hr

end ActsOnCharts
end Charts

universe u v b d
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] {R : RealReductiveGroup 𝔸 H}
  {P Q S : ParabolicPair R} {c : Component H G}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {D : Option (σ.Space →L[ℂ] σ.Space)}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup} {D' : Option (τ.Space →L[ℂ] τ.Space)}
  {x : P.ComplexDual} {y : Q.ComplexDual}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {r : ℂ → ℂ} {V : Set ℂ}

theorem acts_lift (T : (Ind P σ x).IntertwiningMap (Ind Q τ y))
    (h : c.Compatible D D' T.toLinearMap) :
    c.ActsOnCharts false T.toLinearMap (lift T h).toLinearMap := by
  intro F b
  cases b <;> exact res_lift T h F _

theorem acts_liftOuter [IsTopologicalGroup G] (e : c.Outer P S)
    (T : (Ind S (e.act σ) (e.parameter x)).IntertwiningMap (Ind Q τ y))
    (h : c.Compatible D D' T.toLinearMap) :
    c.ActsOnCharts true (T.toLinearMap.comp (e.translateByτ σ x)) (liftOuter e T h).toLinearMap := by
  intro F b
  cases b <;> exact res_liftOuter e T h F _

variable (hp : ∀ z, c.FlatAt σ D (p z)) (hq : ∀ z, c.FlatAt τ D' (q z))

theorem chartRegularity_lift
    {J N : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
    (hJ : ∀ z, c.Compatible D D' (J z).toLinearMap) (hN : ∀ z, c.Compatible D D' (N z).toLinearMap)
    (hm : Tested (p 0) (q 0) J (fun f => MeromorphicOn f V))
    (hc : Tested (p 0) (q 0) N (fun f => ContinuousAt f 0))
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, J z f = r z • N z f) :
    ChartRegularity hp hq (fun z => lift (J z) (hJ z)) (fun z => lift (N z) (hN z)) r V :=
  ⟨tested_lift (hp 0) hp (hq 0) hq hJ hm, tested_lift (hp 0) hp (hq 0) hq hN hc,
    lift_normalization hJ hN he⟩

theorem chartRegularity_liftOuter [IsTopologicalGroup G] (e : c.Outer P S)
    {J N : ∀ z, (Ind S (e.act σ) (e.parameter (p z))).IntertwiningMap (Ind Q τ (q z))}
    (hJ : ∀ z, c.Compatible D D' (J z).toLinearMap) (hN : ∀ z, c.Compatible D D' (N z).toLinearMap)
    (hm : Tested (e.parameter (p 0)) (q 0) J (fun f => MeromorphicOn f V))
    (hc : Tested (e.parameter (p 0)) (q 0) N (fun f => ContinuousAt f 0))
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, J z f = r z • N z f) :
    ChartRegularity hp hq (fun z => liftOuter e (J z) (hJ z)) (fun z => liftOuter e (N z) (hN z)) r V :=
  ⟨tested_liftOuter (hp 0) hp (hq 0) hq e hJ hm, tested_liftOuter (hp 0) hp (hq 0) hq e hN hc,
    liftOuter_normalization e hJ hN he⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
