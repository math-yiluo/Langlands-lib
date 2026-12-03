import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.Analysis.Real.Sqrt

/-! # Positive scalar splitting of real similitudes -/

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

variable {A : Type*} [Ring A] [Algebra ℝ A] (σ : AlgebraInvolution ℝ A)

/-- Multiply the positive scalar by the unitary factor. -/
def positiveScalarUnitaryProduct : Units.posSubgroup ℝ × σ.unitary →* σ.similitudes :=
  σ.scalarUnitaryProduct.comp ((Units.posSubgroup ℝ).subtype.prodMap (MonoidHom.id σ.unitary))

@[simp] theorem positiveScalarUnitaryProduct_apply (t : Units.posSubgroup ℝ) (u : σ.unitary) :
    σ.positiveScalarUnitaryProduct (t, u) = σ.scalarSimilitude t.val * σ.unitaryInclusion u :=
  rfl

theorem positiveScalarUnitaryProduct_injective :
    Function.Injective σ.positiveScalarUnitaryProduct := by
  intro ⟨a, u⟩ ⟨b, v⟩ h
  have hm := congrArg (fun g : σ.similitudes => (σ.multiplier g : ℝ)) h
  change ((a.val : ℝ) ^ 2) * 1 = ((b.val : ℝ) ^ 2) * 1 at hm
  simp only [mul_one] at hm
  have ha : 0 < (a.val : ℝ) := a.property
  have hb : 0 < (b.val : ℝ) := b.property
  have hab : (a.val : ℝ) = b.val := (pow_left_inj₀ ha.le hb.le (by decide : 2 ≠ 0)).mp hm
  have he : a = b := Subtype.ext (Units.ext hab)
  subst b
  rw [positiveScalarUnitaryProduct_apply, positiveScalarUnitaryProduct_apply] at h
  refine Prod.ext rfl (Subtype.ext ?_)
  exact congrArg (fun g : σ.similitudes => g.val.1) (mul_left_cancel h)

theorem positiveScalarUnitaryProduct_surjective
    (hpos : ∀ g : σ.similitudes, 0 < (σ.multiplier g : ℝ)) :
    Function.Surjective σ.positiveScalarUnitaryProduct := by
  intro g
  let t := Units.mk0 (Real.sqrt (σ.multiplier g : ℝ)) (Real.sqrt_pos.mpr (hpos g)).ne'
  have ht : t ^ 2 = σ.multiplier g := Units.ext (Real.sq_sqrt (hpos g).le)
  let g₀ := (σ.scalarSimilitude t)⁻¹ * g
  have hg₀ : g₀ ∈ σ.multiplier.ker := by
    change σ.multiplier ((σ.scalarSimilitude t)⁻¹ * g) = 1
    rw [_root_.map_mul σ.multiplier, _root_.map_inv σ.multiplier, multiplier_scalarSimilitude,
      ht, inv_mul_cancel]
  let u := σ.unitaryEquivKernel.symm ⟨g₀, hg₀⟩
  have hu : σ.unitaryInclusion u = g₀ :=
    congrArg Subtype.val (σ.unitaryEquivKernel.apply_symm_apply ⟨g₀, hg₀⟩)
  refine ⟨(⟨t, Real.sqrt_pos.mpr (hpos g)⟩, u), ?_⟩
  rw [positiveScalarUnitaryProduct_apply, hu]
  change σ.scalarSimilitude t * ((σ.scalarSimilitude t)⁻¹ * g) = g
  rw [mul_inv_cancel_left]

/-- Positive real multiplier gives a direct product with the actual unitary group. -/
def positiveScalarUnitaryEquiv
    (hpos : ∀ g : σ.similitudes, 0 < (σ.multiplier g : ℝ)) :
    Units.posSubgroup ℝ × σ.unitary ≃* σ.similitudes :=
  MulEquiv.ofBijective σ.positiveScalarUnitaryProduct
    ⟨σ.positiveScalarUnitaryProduct_injective, σ.positiveScalarUnitaryProduct_surjective hpos⟩

end Langlands.Shimura.AlgebraInvolution
