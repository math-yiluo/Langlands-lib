import Langlands.Stabilization.Local.EndoscopicIrrelevant
import Langlands.Stabilization.Local.EndoscopicThetaProof
import Langlands.Stabilization.Local.StableDescentProof

/-! # Cancellation after transfer to nonrelevant Levi subgroups -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.EndoscopicFamily
open Endoscopy.SimultaneousTransfer CompactSystem StableSystem

universe u v w r t k l p z m n h j

variable {I : Type l} {A : Finset I} {f a : I → ℂ}

theorem CharacterPacket.sum_ratio (D : CharacterPacket.{u,n,l} A f) (r : D.Ω)
    (hr : r ∈ D.region) : ∑ z, D.ratio z r = 0 := by
  obtain ⟨σ, c, hc, he⟩ := D.translate r hr
  have h : c * (∑ z, D.ratio z r) = ∑ z, D.ratio z r := by
    rw [mul_sum]
    exact Fintype.sum_equiv σ _ _ fun z => (he z).symm
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hc)
  rw [sub_mul, h, one_mul, sub_self]

theorem CharacterPacket.sum_zero (D : CharacterPacket.{u,n,l} A f) : ∑ i ∈ A, f i = 0 := by
  have hzero : ∑ z, f (D.index z) = 0 := by
    simp_rw [D.transition]
    rw [← map_sum]
    apply D.supported
    intro r hr
    rw [Finset.sum_apply, ← sum_mul, D.sum_ratio r hr, zero_mul]
  have heq : (D.mult : ℂ) * (∑ i ∈ A, f i) = ∑ z, f (D.index z) := by
    rw [mul_sum, ← sum_fiberwise_of_maps_to (s := univ) (g := D.index) (t := A)
      (fun z _ => D.mem z)]
    refine sum_congr rfl fun i hi => ?_
    have hc := D.uniform i hi
    rw [← hc, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun z hz => congrArg f (mem_filter.mp hz).2.symm
  exact (mul_eq_zero.mp (heq.trans hzero)).resolve_left (Nat.cast_ne_zero.mpr D.pos)

theorem Packets.cancel [Fintype I] (h : Packets.{u,l,n} a f) : ∑ i, a i • f i = 0 := by
  obtain ⟨π, h⟩ := h
  rw [← sum_fiberwise univ π]
  refine sum_eq_zero fun i _ => ?_
  rcases h i with h | ⟨⟨c, hc⟩, ⟨D⟩⟩
  · refine sum_eq_zero fun j hj => ?_
    rcases h j hj with ha | hf
    · rw [ha, zero_smul]
    · rw [hf, smul_zero]
  · calc
      _ = ∑ j ∈ univ.filter (fun j => π j = i), c • f j := by
        exact sum_congr rfl fun j hj => by rw [hc j hj]
      _ = 0 := by rw [← Finset.smul_sum, D.sum_zero, smul_zero]

theorem endoscopicIrrelevant : EndoscopicIrrelevantStatement.{u,v,w,r,t,k,l,p,z,m,n,h,j} := by
  intro ι A B X W _ _ F S V _ _ base E _ _ _ H _ U _ _ p Δ dim δ sep step x
  apply sep
  intro i
  induction i using (measure dim).wf.induction with
  | h i ih =>
    rcases step i with ⟨κ, _, C, D, T, P, lower, c, hr, hs, hb, blocks⟩ | induced
    · have hst := Coordinates.stableDescent S T P base lower (δ i) c hr hs hb
      have hz := (blocks x).cancel
      rw [Fintype.sum_prod_type] at hz
      simp only [theta_apply, stable, LinearMap.comp_apply, map_sum, map_smul, hst, Finset.smul_sum]
      simpa only [restricted, mul_smul] using hz
    · let L : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ := LinearMap.applyₗ (F.theta S base x)
      have hle : Submodule.span ℂ (δ '' {j | dim j < dim i}) ≤ LinearMap.ker L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        exact LinearMap.mem_ker.mpr (ih j hj)
      exact LinearMap.mem_ker.mp (hle induced)

end Langlands.Stabilization.Local.EndoscopicFamily
