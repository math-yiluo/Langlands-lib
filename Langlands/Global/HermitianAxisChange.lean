import Langlands.Global.HermitianComplementTwist

/-! # Transport of the complementary orbit in displacement coordinates -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

open Langlands.Shimura Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
local notation "V" => (D × D × D)

namespace FrameAxis
variable (s : FrameAxis) (σ : AlgebraInvolution R D) (b : Dˣ)

/-- Right factor restoring the chosen vector after a change of line. -/
def rightFactor (s : FrameAxis) (b : Dˣ) : Dˣ := match s with
  | first => b⁻¹
  | middle => 1

theorem rightFactor_inv : s.rightFactor b⁻¹ = (s.rightFactor b)⁻¹ := by
  cases s <;> simp [rightFactor]

/-- Apply the line change and restore the distinguished vector. -/
def twistVector : V ≃+ V := (frameDisplacement b⁻¹).trans (frameRightEquiv (s.rightFactor b))

/-- On the weighted displacement the left multiplier is the inverse adjoint. -/
def twistCube : V ≃+ V :=
  (frameDisplacement (σ.units b)).trans (frameRightEquiv (s.rightFactor b))

theorem twistVector_apply (x : V) :
    s.twistVector b x = frameRight (s.rightFactor b).val (b.val * x.1,x.2) := by
  change frameRight _ ((↑(b⁻¹)⁻¹ : D) * x.1,x.2) = _
  rw [inv_inv]

theorem twistCube_apply (x : V) : s.twistCube σ b x =
    frameRight (s.rightFactor b).val (σ (↑b⁻¹ : D) * x.1,x.2) := by
  rw [← σ.units_val,σ.units_inv]; rfl

theorem twistVector_vector : s.twistVector b s.vector = s.vector := by
  rw [twistVector_apply]
  cases s <;> simp [vector,rightFactor,frameRight]

theorem twistVector_inv (x : V) : s.twistVector b⁻¹ (s.twistVector b x) = x := by
  rw [twistVector_apply,twistVector_apply,rightFactor_inv]
  ext <;> simp [frameRight,← mul_assoc]

theorem twistCube_inv (x : V) : s.twistCube σ b⁻¹ (s.twistCube σ b x) = x := by
  rw [twistCube_apply,twistCube_apply,rightFactor_inv,inv_inv]
  ext <;> simp [frameRight,← mul_assoc,← σ.apply_mul]

theorem twistVector_smul (r : R) (x : V) :
    s.twistVector b (r • x) = r • s.twistVector b x := by
  rw [twistVector_apply,twistVector_apply]
  ext <;> simp [frameRight]

end FrameAxis

namespace IsComplementFrameTwist
variable {σ : AlgebraInvolution R D} {a d b : Dˣ} {e : R} {I : AddSubgroup D}
    (h : IsComplementFrameTwist σ a d b e I) (s : FrameAxis)
local notation "p" => (1-e)
local notation "U" => (frameLineChange R b)
include h

theorem coeff_inv : p • ((↑d⁻¹ : D) * σ (↑b⁻¹ : D)) = p • (b.val * (↑a⁻¹ : D)) := by
  have ht := congrArg (fun z => (↑d⁻¹ : D) * z * (↑a⁻¹ : D)) h.coeff
  simp only [mul_smul_comm,smul_mul_assoc] at ht
  rwa [← mul_assoc, mul_assoc _ a.val,a.mul_inv,mul_one,← mul_assoc (↑d⁻¹ : D),
    d.inv_mul,one_mul] at ht

theorem complementVector (x : V) :
    s.complementVector d e (s.twistCube σ b x) = s.twistVector b (s.complementVector a e x) := by
  rw [FrameAxis.complementVector,FrameAxis.complementVector,s.twistVector_smul,
    map_add,s.twistVector_vector,smul_add,smul_add]
  congr 1
  rw [s.twistVector_apply,s.twistCube_apply]
  have ht := congrArg (fun z => z * x.1 * (s.rightFactor b).val) h.coeff_inv
  simp only [smul_mul_assoc,mul_assoc] at ht
  refine Prod.ext ?_ rfl
  change p • ((↑d⁻¹ : D) * (σ (↑b⁻¹ : D) * x.1 * (s.rightFactor b).val)) =
    p • (b.val * ((↑a⁻¹ : D) * x.1) * (s.rightFactor b).val)
  simpa only [mul_assoc] using ht

theorem transport_vector (g : frameUnitary σ a.val) :
    p • (h.transport g).val s.vector = s.twistVector b (p • g.val s.vector) := by
  rw [h.transport_compl,s.twistVector_smul,s.twistVector_apply]
  have hu : (U).symm s.vector = frameRight (s.rightFactor b).val s.vector := by
    cases s <;> ext <;> simp [frameLineChange,FrameAxis.vector,FrameAxis.rightFactor,frameRight]
  rw [hu,frameUnitary_right σ a.val a.isUnit]
  congr 1
  ext <;> simp [frameLineChange,frameRight,mul_assoc]

variable (H : IsFrameCongruenceLevel σ a.val I) (K : IsFrameCongruenceLevel σ d.val I)
include H

theorem maps_cube : MapsTo (s.twistCube σ b) (frameCube I) (frameCube I) := by
  intro x hx
  rw [s.twistCube_apply]
  have ht {z : D} (hz : z ∈ I) : z * (s.rightFactor b).val ∈ I := by
    cases s
    · exact h.rightInv hz
    · simpa [FrameAxis.rightFactor] using hz
  exact ⟨ht (h.adjoint_rightInv H hx.1),ht hx.2.1,ht hx.2.2⟩

theorem maps_complement : MapsTo (s.twistVector b) (s.complementOrbit H e) (s.complementOrbit K e) := by
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨_,⟨h.transport g,h.transport_mem H K hg,rfl⟩,h.transport_vector s g⟩

include K

theorem bijOn_cube : BijOn (s.twistCube σ b) (frameCube I) (frameCube I) := by
  refine ⟨h.maps_cube s H,(s.twistCube σ b).injective.injOn,?_⟩
  intro x hx
  refine ⟨_,h.symm.maps_cube s K hx,?_⟩
  simpa only [inv_inv] using s.twistCube_inv σ b⁻¹ x

theorem mem_complement_iff (x : V) :
    s.complementVector d e (s.twistCube σ b x) ∈ s.complementOrbit K e ↔
      s.complementVector a e x ∈ s.complementOrbit H e := by
  rw [h.complementVector]
  refine ⟨fun hx => ?_,fun hx => h.maps_complement s H K hx⟩
  simpa only [s.twistVector_inv] using h.symm.maps_complement s K H hx

end IsComplementFrameTwist
end Langlands.Global.WeilSiegel
