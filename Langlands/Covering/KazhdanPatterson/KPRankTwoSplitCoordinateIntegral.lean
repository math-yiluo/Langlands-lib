import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCoordinates
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped CompactlySupported
namespace Langlands.KazhdanPatterson.RankTwoMoments.SplitCoordinates
open Langlands.QuotientIntegration

variable {H : Type} [Group H] [TopologicalSpace H]
    {Λ : Subgroup H} {D : LeftQuotient Λ → ℝ} (S : SplitCoordinates Λ D)
local notation "Q" => LeftQuotient Λ
local notation "p" => leftQuotientMap Λ

/-- Express a quotient test in height and compact coordinates. -/
def pull (f : C_c(Q, ℂ)) : C_c(ℝ × S.A, ℂ) :=
  ⟨⟨f ∘ S.e.symm, f.continuous.comp S.e.symm.continuous⟩, f.hasCompactSupport.comp_homeomorph S.e.symm⟩

theorem pull_apply (f : C_c(Q, ℂ)) (z : ℝ × S.A) : S.pull f z = f (S.e.symm z) := rfl

variable [IsTopologicalGroup H]

private theorem lift_compact (a : S.A) :
    ∃ x : H, ∀ z : Q, rightTranslate Λ x z = S.e.symm ((S.e z).1,(S.e z).2 * a) := by
  obtain ⟨x,hx⟩ := Quotient.exists_rep (S.e.symm (0,a))
  have he : S.e (p x) = (0,a) := by rw [show p x = _ from hx,S.e.apply_symm_apply]
  have hd : D (p x) = 0 := by rw [← S.fst,he]
  have ha : S.part x = a := congrArg Prod.snd he
  refine ⟨x,fun z => ?_⟩
  have h := S.translate x (S.e z).1 (S.e z).2
  rwa [Prod.mk.eta,S.e.symm_apply_apply,hd,ha,add_zero,mul_comm a] at h

variable [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
    [MeasurableSpace S.A] [BorelSpace S.A]
    (μ : Measure S.A) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {ν : Measure (LeftQuotient Λ)} [ν.Regular]

/-- The measure factor in product coordinates is fixed by the degree marginal. -/
theorem integral_pull (hinv : ∀ x, MeasurePreserving (rightTranslate Λ x) ν ν) {c : ℂ}
    (hD : ∀ u : ℝ → ℂ, Integrable u → (∫ z, u (D z) ∂ν) = c * ∫ t, u t)
    (f : C_c(Q, ℂ)) :
    (∫ z, f z ∂ν) = c * ∫ t, ∫ a, S.pull f (t,a) ∂μ := by
  let : SecondCountableTopology (Q) := S.e.secondCountableTopology
  let : LocallyCompactSpace (Q) := S.e.locallyCompactSpace_iff.mpr inferInstance
  let : T2Space (Q) := S.e.isEmbedding.t2Space
  let g := S.pull f
  let B := fun z : Q => fun a : S.A => g ((S.e z).1,(S.e z).2 * a)
  have hB : Continuous (Function.uncurry B) := by
    have he := S.e.continuous.comp (continuous_fst (Y := S.A))
    exact g.continuous.comp (he.fst.prodMk (he.snd.mul continuous_snd))
  have hi (a : S.A) : Integrable (fun z => B z a) ν ∧
      (∫ z, ‖B z a‖ ∂ν) = ∫ z, ‖f z‖ ∂ν ∧ (∫ z, B z a ∂ν) = ∫ z, f z ∂ν := by
    obtain ⟨x,hx⟩ := S.lift_compact a
    have he : (fun z => B z a) = fun z => f (rightTranslate Λ x z) := funext fun z =>
      congrArg f (hx z).symm
    have hm := (rightTranslate Λ x).toMeasurableEquiv.measurableEmbedding
    have hh : ∀ z, B z a = f (rightTranslate Λ x z) := congrFun he
    simp only [hh]
    exact ⟨(hinv x).integrable_comp_of_integrable
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport),
      (hinv x).integral_comp hm (fun z => ‖f z‖), (hinv x).integral_comp hm f⟩
  have hb : Integrable (Function.uncurry B) (ν.prod μ) := by
    refine (integrable_prod_iff' hB.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun a => (hi a).1, ?_⟩
    change Integrable (fun a => ∫ z, ‖B z a‖ ∂ν) μ
    simp only [fun a => (hi a).2.1]
    exact integrable_const _
  have hg : Integrable g (volume.prod μ) :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  calc
    (∫ z, f z ∂ν) = ∫ a, ∫ z, B z a ∂ν ∂μ := by simp [fun a => (hi a).2.2]
    _ = ∫ z, ∫ a, B z a ∂μ ∂ν := (integral_integral_swap hb).symm
    _ = ∫ z, ∫ a, g (D z,a) ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      rw [← S.fst z]
      exact integral_mul_left_eq_self (fun a => g ((S.e z).1,a)) (S.e z).2
    _ = _ := hD _ hg.integral_prod_left

end Langlands.KazhdanPatterson.RankTwoMoments.SplitCoordinates
