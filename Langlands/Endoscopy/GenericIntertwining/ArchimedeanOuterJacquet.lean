import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentJacquet
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonal

/-! # The translated Jacquet equation on smooth orthogonal induction -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.Outer

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 H}
  {P Q S : ParabolicPair R} {c : Component H G} (e : c.Outer P S) {U : Subgroup H}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {χ : U →* ℂˣ} (D : Option (σ.Space →L[ℂ] σ.Space))

/-- Restriction to the identity chart after `L(ε)`. -/
def translated (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (D : Option (σ.Space →L[ℂ] σ.Space)) : c.induced P σ ν D →ₗ[ℂ]
    S.normalizedInductionSmooth (e.act σ) (e.parameter ν) :=
  (c.res _ D false).comp (e.left σ ν D).toLinearMap

theorem translated_eq (F : c.induced P σ ν D) :
    e.translated σ ν D F = e.translateByτ σ ν (c.res _ D true F) :=
  e.res_left σ ν D F false

/-- If the parabolic misses the other component, every section of the transported
induction occurs, even on full sections whose first chart vanishes. -/
theorem translated_onto (f : S.normalizedInductionSmooth (e.act σ) (e.parameter ν)) :
    ∃ F : c.induced P σ ν none, c.res _ none false F = 0 ∧ e.translated σ ν none F = f := by
  have hm : ∀ m v, (e.act σ).action (e.symm.levi m) v = σ.action m v := by
    intro m v
    change σ.action (e.levi (e.levi.symm m)) v = _
    rw [e.levi.apply_symm_apply]
  have hg := (e.symm.pull (e.act σ) (e.parameter ν) (τ := σ) (.id ℂ σ.Space) hm f).property
  change (fun x => f.val (c.τ x)) ∈ P.normalizedInductionSmooth σ
    (e.symm.parameter (e.parameter ν)) at hg
  rw [symm_parameter] at hg
  let g : P.normalizedInductionSmooth σ ν := ⟨fun x => f.val (c.τ x), hg⟩
  let pair : Bool → P.normalizedInductionSmooth σ ν := fun b => if b then g else 0
  obtain ⟨F,hF⟩ := (c.independent _).surjective pair
  have hr (b : Bool) : c.res _ none b F = pair b := congrFun hF b
  refine ⟨F, hr false, ?_⟩
  rw [translated_eq, hr]
  apply Subtype.ext
  funext x
  change f.val (c.τ (c.τ x)) = f.val x
  rw [twist_twice]

section Integral

variable [MeasurableSpace H] {a : JacquetCell U} {ω : Module.Dual ℂ (e.act σ).Space}
    {p : ℂ → P.ComplexDual} {Ω : ∀ z, Whittaker.functionals U χ
      (Ind S (e.act σ) (e.parameter (p z)))} {B A : Set ℂ}

theorem left_integral (h : Continues a χ (e.act σ) (fun z => e.parameter (p z)) ω Ω B A)
    {z : ℂ} (hz : z ∈ A) (F : c.induced P σ (p z) D) :
    let K := fun n : a.domain => ω (F.val ((c.inc n.val)⁻¹ * c.inc a.long * c.ε)) *
      (χ (Subgroup.inclusion a.le n) : ℂ)⁻¹
    Integrable K a.μ ∧ (∫ n, K n ∂a.μ) =
      (c.pull (σ := e.act σ) D (Ω z)).val (e.left σ (p z) D F) :=
  c.pull_integral (σ := e.act σ) D h hz (e.left σ (p z) D F)

theorem left_analytic (h : Continues a χ (e.act σ) (fun z => e.parameter (p z)) ω Ω B A)
    (F : ∀ z, c.induced P σ (p z) D)
    (hf : ∀ z k, k ∈ R.maximalCompact → (F z).val (c.chart true k) = (F 0).val (c.chart true k)) :
    AnalyticOnNhd ℂ (fun z =>
      (c.pull (σ := e.act σ) D (Ω z)).val (e.left σ (p z) D (F z))) B := by
  apply h.analytic (fun z => e.translated σ (p z) D (F z))
  intro z k hk
  simp only [translated_eq, translateByτ_apply]
  exact hf z _ (e.compact k hk)

end Integral

variable {w : WeylLift S Q} (D' : Option ((w.act (e.act σ)).Space →L[ℂ] (w.act (e.act σ)).Space))
  {T : w.Operator (e.act σ) (e.parameter ν)}
  {Ωε : Whittaker.functionals U χ (Ind S (e.act σ) (e.parameter ν))}
  {Ωw : Whittaker.functionals U χ (Ind Q (w.act (e.act σ)) (w.parameter (e.parameter ν)))}

/-- The connected Weyl representative is the residual factor of the full
representative `c.inc w.rep * c.ε`. Its source is the transported parabolic. -/
theorem exceptional (h : w.WhittakerEquation (e.act σ) (e.parameter ν) T Ωε Ωw)
    (N : (c.induction P σ ν D).IntertwiningMap
      (c.induction Q (w.act (e.act σ)) (w.parameter (e.parameter ν)) D'))
    (hN : ∀ F, c.res _ D' false (N F) = T (e.translateByτ σ ν (c.res _ D true F))) :
    (c.pull D' Ωw).val.comp N.toLinearMap =
      (c.pull (σ := e.act σ) D Ωε).val.comp (e.left σ ν D).toLinearMap := by
  apply LinearMap.ext
  intro F
  change Ωw.val (c.res _ D' false (N F)) = Ωε.val (e.translated σ ν D F)
  rw [hN, translated_eq]
  exact LinearMap.congr_fun h _

theorem exceptional_iff (N : (c.induction P σ ν none).IntertwiningMap
      (c.induction Q (w.act (e.act σ)) (w.parameter (e.parameter ν)) D'))
    (hN : ∀ F, c.res _ D' false (N F) = T (e.translateByτ σ ν (c.res _ none true F))) :
    (c.pull D' Ωw).val.comp N.toLinearMap =
      (c.pull none Ωε).val.comp (e.left σ ν none).toLinearMap ↔
        w.WhittakerEquation (e.act σ) (e.parameter ν) T Ωε Ωw := by
  refine ⟨fun h => ?_, fun h => e.exceptional none D' h N hN⟩
  apply LinearMap.ext
  intro f
  obtain ⟨F, _, rfl⟩ := e.translated_onto f
  have he := LinearMap.congr_fun h F
  change Ωw.val (c.res _ D' false (N F)) = Ωε.val (e.translated σ ν none F) at he
  rw [hN, ← e.translated_eq] at he
  exact he

/-- On two independent charts the lift requires no compatibility hypothesis. -/
theorem liftOuter_iff :
    (c.pull none Ωw).val.comp
        (liftOuter e T (c.compatible_none none T.toLinearMap)).toLinearMap =
      (c.pull none Ωε).val.comp (e.left σ ν none).toLinearMap ↔
        w.WhittakerEquation (e.act σ) (e.parameter ν) T Ωε Ωw :=
  e.exceptional_iff none _ (fun F => res_liftOuter e T _ F false)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component.Outer
