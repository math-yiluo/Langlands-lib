import Langlands.Stabilization.Local.WeightedCharacters.GlobalExpansion
import Langlands.Stabilization.Local.WeightedCharacters.GlobalStableProof

/-! # Regrouping global weighted characters by intermediate translates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory GlobalWeights Coefficient Classical Finset

universe u v w e x t r k b i a y

/-- The coefficient `iLevi` of three elliptic data factors through the middle one,
since each is a ratio of barred centre orders. -/
private lemma weight_factor {W : Type y} [Group W] [TopologicalSpace W]
    (D E F : Elliptic W) : D.weight F = E.weight F * D.weight E := by
  unfold Elliptic.weight iLevi
  rw [ite_eq_left D.elliptic, ite_eq_left E.elliptic, ite_eq_left D.elliptic, ← Rat.cast_mul]
  congr 1
  have he : (barredCentreOrder E.D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr E.finiteOrder
  field_simp

private lemma sum_incidence {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
    (U : J → Finset K) (f : J → K → ℂ) :
    ∑ j, ∑ z ∈ U j, f j z = ∑ z, ∑ j ∈ univ.filter (fun j => z ∈ U j), f j z := by
  symm
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  have h : univ.filter (fun z => z ∈ U j) = U j := by ext; simp
  rw [h]

theorem globalExpansion : GlobalExpansionStatement.{u,v,w,e,x,t,r,k,b,i,a,y} := by
  intro Z _ T E _ _ _ _ Λ _ C S I W _ _ P A D B d μ hc
  have hl (j : ↥P.S) := (globalStable (D.G j) B d μ (hc j)).1
  constructor
  · constructor
    · intro f g
      unfold GlobalExpansion.endoscopic CentreTranslates.sum
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp only
      rw [map_add, (hl j).map_add, mul_add]
    · intro c f
      unfold GlobalExpansion.endoscopic CentreTranslates.sum
      rw [smul_eq_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only
      rw [map_smul, (hl j).map_smul, smul_eq_mul, mul_left_comm]
  intro f
  let F := fun l (z : ↥(S.support l)) (j : ↥P.S) => (D.G j).term B d l z (D.transfer j f)
  let H := fun l (z : ↥(S.support l)) (j : ↥P.S) (h : Relative S l) =>
    (P.G j).weight (D.L l z) * F l z j h
  have hint (l : Λ) (z : ↥(S.support l)) (j : ↥P.S) (hj : j ∈ D.upper l z) :
      Integrable (H l z j) (μ l) :=
    ((hc j l z (mem_filter.mp hj).2).2 (D.transfer j f)).const_mul _
  have ht (l : Λ) (z : ↥(S.support l)) :
      D.term B d l z f = fun h => ∑ j ∈ D.upper l z, H l z j h := by
    funext h
    unfold GlobalExpansion.term GlobalExpansion.mid
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    exact mul_left_comm _ _ _
  constructor
  · intro l z
    rw [ht]
    exact integrable_finsetSum _ (hint l z)
  unfold GlobalExpansion.endoscopic CentreTranslates.sum StableLevis.stable
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_incidence (fun j => (D.G j).lifts l)
    (fun j z => (P.G j).weight P.M * ∫ h, F l z j h ∂μ l)]
  refine sum_congr rfl fun z _ => ?_
  rw [ht, integral_finsetSum _ (hint l z), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [H]
  rw [integral_const_mul, weight_factor _ (D.L l z) P.M, mul_assoc]

end Langlands.Stabilization.Local.WeightedCharacters
