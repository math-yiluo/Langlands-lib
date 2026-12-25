import Langlands.Stabilization.Local.WeightedCharacters.GlobalStable
import Langlands.Endoscopy.SimultaneousTransferQuotient

/-! # Linearity and stable orbital equivalence for global characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Finset

universe u v w e x t r k b i a

private lemma induction_linear {A : Tests.{u,v}} (D : StableInduction.{u,v,w,t,r,i,a} A)
    (hc : D.Converges) : IsLinearMap ℂ D.eval := by
  constructor
  · intro f g
    unfold StableInduction.eval
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_add, integral_add (hc j f) (hc j g), mul_add]
  · intro c f
    unfold StableInduction.eval
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_smul, smul_eq_mul, integral_const_mul]
    exact mul_left_comm _ _ _

theorem globalStable : GlobalStableStatement.{u,v,w,e,x,t,r,k,b,i,a} := by
  intro Z _ T E _ _ _ _ Λ _ C S I A P B d μ hc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f g
    unfold StableLevis.stable
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    rw [← integral_add ((hc l z hz).2 f) ((hc l z hz).2 g)]
    apply integral_congr_ae
    filter_upwards [(hc l z hz).1] with y hy
    unfold StableLevis.term
    rw [(induction_linear _ hy).map_add, mul_add]
  · intro c f
    unfold StableLevis.stable
    rw [smul_eq_mul, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(hc l z hz).1] with y hy
    unfold StableLevis.term
    rw [(induction_linear _ hy).map_smul, smul_eq_mul, mul_left_comm]
  · intro f g h
    rw [((orbitalQuotient A).1 f g).mpr h]

end Langlands.Stabilization.Local.WeightedCharacters
