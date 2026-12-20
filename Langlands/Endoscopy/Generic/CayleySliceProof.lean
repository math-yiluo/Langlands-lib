import Langlands.Endoscopy.Generic.CayleySlice
import Langlands.Endoscopy.Generic.SliceDifferentialProof
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-! # Local equivariance of the Cayley transform for a twisted slice -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter
open scoped _root_.Topology
universe g h

namespace CayleySlice
variable {A : Type} [NormedRing A] {G : Type g} [Group G]

private theorem reverse {a X : A} (ha : a * (1 - X) = 1 + X) (hu : IsUnit (1 - X)) :
    (1 - X) * a = 1 + X := by
  apply hu.mul_right_cancel
  rw [mul_assoc, ha]
  noncomm_ring

private theorem conj (ρ : G →* A) (g k : G) {X Y : A}
    (hg : ρ g * (1 - X) = 1 + X) (hk : ρ k⁻¹ * X * ρ k = Y) :
    ρ (k⁻¹ * g * k) * (1 - Y) = 1 + Y := by
  have h : ρ k * ρ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h' : ρ k⁻¹ * ρ k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have he : ρ k * (1 - Y) = (1 - X) * ρ k := by
    rw [← hk, mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, ← mul_assoc, h, one_mul]
  rw [map_mul, map_mul, mul_assoc, he, ← mul_assoc, mul_assoc (ρ k⁻¹), hg,
    mul_add, mul_one, add_mul, h', hk]

private theorem inv (ρ : G →* A) (g : G) {X : A} (hg : ρ g * (1 - X) = 1 + X) :
    ρ g⁻¹ * (1 - -X) = 1 + -X := by
  rw [sub_neg_eq_add, ← hg, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul,
    sub_eq_add_neg]

end CayleySlice

open CayleySlice in
theorem cayleySlice : CayleySliceStatement.{g,h} := by
  intro F _ M T _ _ _ _ _ _ _ _ _ _ A _ _ _ G _ _ _ H _ _ _ θ ι m e b C L ρ i σ
    hι hρ he hb hc hd h1 hm hs hx hC hL c
  have hu : ∀ᶠ v in 𝓝 (0 : M × T), IsUnit (1 - i v) := by
    have h : ContinuousAt (fun v => 1 - i v) 0 := (continuous_const.sub i.continuous).continuousAt
    exact h.preimage_mem_nhds (Units.isOpen.mem_nhds (show IsUnit (1 - i 0) by simp))
  have heq : ∀ᶠ v in 𝓝 (0 : M × T), ∀ g, ρ g * (1 - i v) = 1 + i v → g = e v := by
    filter_upwards [hu, hc] with v hv hc' g hg
    exact hρ (hv.mul_right_cancel (hg.trans hc'.symm))
  have ht : Tendsto (fun y : T => ((0 : M),y)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hm' : Tendsto (fun x : M => (x,(0 : T))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hfix : ∀ᶠ y in 𝓝 (0 : T), ι (b y) = e (0,y) := by
    filter_upwards [ht heq, hd] with y hy hy'
    exact hy _ hy'
  refine sliceDifferential θ ι m e b C L he hb hfix ?_ ?_ ?_
  · filter_upwards [hm' heq, hm' hc, hm' hu] with x he' hc' hu'
    apply he' ((θ (e (x,0)))⁻¹)
    have hr := congrArg σ (reverse hc' hu')
    simpa only [hm, map_sub, map_add, h1, hx, hs] using hr
  · have ht' : Tendsto (fun x => C x - x) (𝓝 0) (𝓝 0) := by
      simpa [Pi.sub_def] using (C.continuous.sub continuous_id).tendsto 0
    filter_upwards [ht' (hm' heq), hm' hc] with x he' hc'
    exact he' _ (CayleySlice.conj ρ _ _ hc' (hC x))
  · have ht' : Tendsto (fun z => -L z) (𝓝 0) (𝓝 0) := by
      simpa [Pi.neg_def] using L.continuous.neg.tendsto 0
    filter_upwards [ht' hfix, ht' (ht heq), hd] with z hf he' hd'
    apply hι
    rw [map_mul, map_mul, map_inv, map_inv, hf]
    apply he' _
    apply CayleySlice.conj ρ _ _ (CayleySlice.inv ρ _ hd')
    rw [mul_neg, neg_mul, hL, ← map_neg, Prod.neg_mk, neg_zero]

end Langlands.Endoscopy.Generic
