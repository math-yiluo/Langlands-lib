import Langlands.Stabilization.Local.WeightedCharacters.GlobalVanishing
import Langlands.Stabilization.Local.WeightedCharacters.GlobalExpansionProof
import Langlands.Stabilization.Local.WeightedCharacters.PlaceVanishingProof

/-! # Global vanishing from semi-global induction -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Descent MeasureTheory Classical Finset

universe u v w e x t r k b i a g y n

private lemma tensor_vanishes (ha : AuxiliaryDescentStatement.{w,t})
    {J : Type} [Fintype J] {wt row : J → ℂ}
    (h : NonrelevantTensor.{u,v,w,e,x,t,r,b,i,a,g,y,n} wt row) :
    ∑ j, wt j * row j = 0 := by
  cases h with
  | atPlace D μ height f z hp hc hi hn lift hw hs =>
    refine Eq.trans ?_ (placeVanishing.1 D μ height f z hp hc hi hn)
    unfold PlaceCharacter.endoscopic CentreTranslates.sum
    refine Fintype.sum_of_injective lift lift.injective _ _ hs ?_
    intro j
    rw [hw]
  | auxiliary D μ height f hb hi hr lift hw hs =>
    refine Eq.trans ?_ (placeVanishing.{u,v,g,w,r,i,b,t,x,a,e,y,n}.2 ha D μ height f hb hi hr)
    unfold AuxiliaryCharacter.endoscopic
    refine Fintype.sum_of_injective lift lift.injective _ _ hs ?_
    intro j
    rw [hw]

private lemma span_vanishes (ha : AuxiliaryDescentStatement.{w,t})
    {J : Type} [Fintype J] {wt row : J → ℂ}
    (h : row ∈ Submodule.span ℂ {z | NonrelevantTensor.{u,v,w,e,x,t,r,b,i,a,g,y,n} wt z}) :
    ∑ j, wt j * row j = 0 := by
  induction h using Submodule.span_induction with
  | mem z hz => exact tensor_vanishes ha hz
  | zero => simp
  | add z z' _ _ hz hz' => simp only [Pi.add_apply, mul_add, sum_add_distrib, hz, hz', add_zero]
  | smul c z _ hz =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, hz, mul_zero]

theorem globalVanishing : GlobalVanishingStatement.{u,v,w,e,x,t,r,k,b,i,a,g,y,n} := by
  intro ha Z _ T E _ _ _ _ Λ _ C S I W _ _ P A D B d μ hc f hn
  have hv (l : Λ) (z : ↥(S.support l)) : ∀ᵐ h ∂μ l, D.mid l z h f = 0 := by
    filter_upwards [hn l z] with h hh
    unfold GlobalExpansion.mid
    rw [← sum_coe_sort]
    exact span_vanishes ha hh
  refine ⟨hv, ?_⟩
  rw [((globalExpansion D B d μ hc).2 f).2]
  refine sum_eq_zero fun l _ => sum_eq_zero fun z _ => ?_
  have he : D.term B d l z f =ᵐ[μ l] fun _ => (0 : ℂ) := by
    filter_upwards [hv l z] with h hh
    rw [GlobalExpansion.term, hh, mul_zero]
  rw [integral_congr_ae he, integral_zero, mul_zero]

end Langlands.Stabilization.Local.WeightedCharacters
