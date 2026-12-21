import Langlands.Endoscopy.Weighted.LieOrbitFactor
import Langlands.Endoscopy.Weighted.OrdinaryVariation

/-! # Changing the rational base of a Lie factor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieOrbitFactor
open StableOrbit TwistedConjugacy LocalDuality MulAction

variable {Γ S V A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S]
  [MulDistribMulAction Γ S] [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
  {x : fixedPoints Γ V} [CommGroup A] [MulDistribMulAction Γ A]
  (d : LieOrbitFactor S x A) (u : Transporter S x)

/-- The new rational point in the stable class. -/
def newBase : fixedPoints Γ V := ⟨u.val • x.val, u.property⟩

def changeStabilizer : isotropy S x ≃* isotropy S (newBase u) :=
  stabilizerEquivStabilizer (show (newBase u).val = u.val • x.val from rfl)

include d in
theorem changeStabilizer_action (σ : Γ) (a : isotropy S x) :
    changeStabilizer u (σ • a) = σ • changeStabilizer u a := by
  let t := (transporterCocycle S x u).val σ
  have hc : t * (σ • a) = (σ • a) * t := d.e.injective (by rw [map_mul, map_mul, mul_comm])
  have ht : t.val * (σ • a.val) = (σ • a.val) * t.val := congrArg Subtype.val hc
  have hs : σ • u.val = u.val * t.val := (mul_inv_cancel_left _ _).symm
  apply Subtype.ext
  change u.val * (σ • a.val) * u.val⁻¹ = σ • (u.val * a.val * u.val⁻¹)
  rw [smul_mul', smul_mul', smul_inv', hs, mul_assoc u.val t.val, ht]
  group

/-- Change the origin and retain the coefficient group and its character. -/
def rebase : LieOrbitFactor S (newBase u) A where
  h := d.h
  e := (changeStabilizer u).symm.trans d.e
  he σ a := by
    obtain ⟨b, rfl⟩ := (changeStabilizer u).surjective a
    rw [← d.changeStabilizer_action u σ b]
    simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, d.he]
  χ := d.χ
  base := d.value u

/-- Compose a transporter from the new base with the one defining it. -/
def through (g : Transporter S (newBase u)) : Transporter S x :=
  ⟨g.val * u.val, by rw [mul_smul]; exact g.property⟩

theorem class_through (g : Transporter S (newBase u)) :
    d.classOf (through u g) = (d.rebase u).classOf g * d.classOf u := by
  apply Subtype.ext
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  change d.e ((transporterCocycle S x (through u g)).val σ) =
    d.e ((changeStabilizer u).symm ((transporterCocycle S (newBase u) g).val σ)) *
      d.e ((transporterCocycle S x u).val σ)
  rw [← map_mul]
  apply congrArg d.e
  apply Subtype.ext
  change (g.val * u.val)⁻¹ * (σ • (g.val * u.val)) =
    (u.val⁻¹ * (g.val⁻¹ * (σ • g.val)) * u.val) * (u.val⁻¹ * (σ • u.val))
  rw [smul_mul']
  group

theorem value_through (g : Transporter S (newBase u)) :
    d.value (through u g) = (d.rebase u).value g := by
  rw [value, d.class_through, map_mul]
  change _ = d.base * d.χ (d.classOf u) * d.χ ((d.rebase u).classOf g)
  rw [mul_assoc, mul_comm (d.χ (d.classOf u))]

theorem factor_rebase (y : V) : (d.rebase u).factor y = d.factor y := by
  by_cases hy : y ∈ orbit S (newBase u).val ∩ fixedPoints Γ V
  · obtain ⟨⟨g, rfl⟩, hg⟩ := hy
    let a : Transporter S (newBase u) := ⟨g, hg⟩
    have h := d.factor_smul (through u a)
    rw [d.value_through] at h
    change d.factor ((g * u.val) • x.val) = _ at h
    rw [mul_smul] at h
    exact ((d.rebase u).factor_smul a).trans h.symm
  · have he : orbit S (newBase u).val = orbit S x.val := orbit_smul _ _
    have hx := hy
    rw [he] at hx
    rw [not_ne_iff.mp (mt ((d.rebase u).factor_ne_zero).mp hy),
      not_ne_iff.mp (mt d.factor_ne_zero.mp hx)]

/-- With base value one the formula is the ordinary cocharacter weight.
The dual point is inverted to match the positive transporter convention. -/
theorem factor_at_newBase {Y : Type*} [AddCommGroup Y] {ρ : Representation ℤ Γ Y}
    (f : LocallyConstantH1 Γ A ≃* Multiplicative (TorsionCoinvariants ρ))
    (κ : fixedDual ρ) (hc : d.χ = (torsionRestriction ρ κ⁻¹).comp f.toMonoidHom)
    (hu : d.value u = 1) (g : Transporter S (newBase u)) :
    d.factor (g.val • (newBase u).val) =
      transporterWeight d.h (d.rebase u).e (d.rebase u).he f κ⁻¹ g := by
  rw [← d.factor_rebase u, factor_smul, value]
  change ((d.value u * d.χ ((d.rebase u).classOf g) : ℂˣ) : ℂ) = _
  rw [hu, one_mul, hc]
  rfl

end Langlands.Endoscopy.Weighted.LieOrbitFactor
