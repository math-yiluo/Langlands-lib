import Langlands.GroupTheory.ExtensionPushout
import Langlands.GroupTheory.TransferDoubleCoset

/-! # Transfer in the coordinates of a group extension -/

noncomputable section

namespace Langlands.GroupExtensionPushout.Section

universe u v w

variable {W : Type u} {G : Type v} {A : Type w} [Group W] [Group G] [CommGroup A]
    {q : W →* G} (s : Section q)

/-- The kernel coordinate at the translate of a section value. -/
def factor (g : G) (x : W) : q.ker :=
  ⟨s g * x * (s (g * q x))⁻¹, by simp⟩

@[simp] theorem factor_val (g : G) (x : W) :
    (s.factor g x).val = s g * x * (s (g * q x))⁻¹ := rfl

theorem factor_mul (g : G) (x y : W) :
    s.factor g (x * y) = s.factor g x * s.factor (g * q x) y := by
  apply Subtype.ext
  simp only [factor_val, Subgroup.coe_mul, map_mul, mul_assoc g (q x)]
  group

theorem factor_eq (g : G) (x : W) : s.factor g x =
    conjugateKernel q (s g) (s.kernelPart x) * s.factorKernel g (q x) := by
  apply Subtype.ext
  change s g * x * (s (g * q x))⁻¹ =
    (s g * (x * (s (q x))⁻¹) * (s g)⁻¹) * (s g * s (q x) * (s (g * q x))⁻¹)
  group

/-- A section change multiplies the factor on the left and right by the
corresponding kernel elements at the two ends of the translate. -/
theorem factor_change (t : Section q) (g : G) (x : W) :
    t.factor g x = s.kernelPart (t g) * s.factor g x * (s.kernelPart (t (g * q x)))⁻¹ := by
  apply Subtype.ext
  simp only [factor_val, Subgroup.coe_mul, Subgroup.coe_inv, kernelPart, map_apply]
  group

variable [Fintype G]

/-- With inverse section representatives, transfer is the product of the
kernel coordinates indexed by the actual quotient group. -/
theorem transfer_factor (f : q.ker →* A) (x : W) :
    MonoidHom.transfer f x = ∏ g : G, f (s.factor g x) := by
  let e := QuotientGroup.quotientKerEquivOfRightInverse q s s.right_inv
  let : Fintype (W ⧸ q.ker) := Fintype.ofEquiv G e.symm.toEquiv
  let τ : W ⧸ q.ker → W := fun a => (s (e a)⁻¹)⁻¹
  have hτ (a : W ⧸ q.ker) : (τ a : W ⧸ q.ker) = a := by
    apply e.injective
    change q ((s (e a)⁻¹)⁻¹) = e a
    rw [map_inv, s.map_apply, inv_inv]
  have hact (a : W ⧸ q.ker) : e (x⁻¹ • a) = (q x)⁻¹ * e a := by
    induction a using QuotientGroup.induction_on with
    | H y =>
      change q (x⁻¹ * y) = (q x)⁻¹ * q y
      rw [map_mul, map_inv]
  rw [GroupTheory.Transfer.transfer_eq_prod_section f hτ x]
  refine Fintype.prod_equiv (e.toEquiv.trans (Equiv.inv G)) _ _ fun a => ?_
  apply congrArg f
  apply Subtype.ext
  change (τ a)⁻¹ * x * τ (x⁻¹ • a) = s (e a)⁻¹ * x * (s ((e a)⁻¹ * q x))⁻¹
  simp only [τ, hact, mul_inv_rev, inv_inv]

/-- Replacing the section changes a weighted product by two explicit factors
whose weights differ by right translation on the quotient. -/
theorem prod_factor_change (t : Section q) (f : G → q.ker →* A) (x : W) :
    (∏ g : G, f g (t.factor g x)) =
      (∏ g : G, f g (s.kernelPart (t g))) * (∏ g : G, f g (s.factor g x)) *
      (∏ g : G, f (g * (q x)⁻¹) (s.kernelPart (t g)))⁻¹ := by
  have he := Equiv.prod_comp (Equiv.mulRight (q x))
    (fun g => f (g * (q x)⁻¹) (s.kernelPart (t g)))
  simp only [Equiv.coe_mulRight, mul_inv_cancel_right] at he
  simp only [factor_change s t, map_mul, map_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, he]

end Langlands.GroupExtensionPushout.Section
