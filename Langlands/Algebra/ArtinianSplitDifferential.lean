import Langlands.Algebra.ArtinianComplexResidue

/-! # Split images from lifting cycles over a local Artinian ring -/

noncomputable section

universe u

open IsLocalRing
open scoped TensorProduct

namespace Langlands.Algebra

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {L M N : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

local notation "k" => ResidueField R

/-- Reduce a cycle to a cycle of the scalar-extended differential. -/
def residueCycleReduction (d : M →ₗ[R] N) : d.ker →ₗ[R] (d.baseChange k).ker :=
  ((TensorProduct.mk R k M 1).comp d.ker.subtype).codRestrict
      ((d.baseChange k).ker.restrictScalars R) fun z => by
    change (d.baseChange k) ((1 : k) ⊗ₜ[R] z.val) = 0
    rw [LinearMap.baseChange_tmul, show d z.val = 0 from z.property, TensorProduct.tmul_zero]

@[simp]
lemma residueCycleReduction_val (d : M →ₗ[R] N) (z : d.ker) :
    (residueCycleReduction d z).val = (1 : k) ⊗ₜ[R] z.val := rfl

/-- If residue cycles lift modulo boundaries, they lift as cycles.
The correction boundary also lifts along the residue map in the
preceding degree. -/
theorem residueCycleReduction_surjective_of_mod_boundaries
    (b : L →ₗ[R] M) (d : M →ₗ[R] N) (hd : d.comp b = 0)
    (h : ∀ x : (d.baseChange k).ker, ∃ (z : d.ker) (y : k ⊗[R] L),
      x.val = (residueCycleReduction d z).val + (b.baseChange k) y) :
    Function.Surjective (residueCycleReduction d) := by
  intro x
  obtain ⟨z, y, hxy⟩ := h x
  obtain ⟨a, ha⟩ := quotientTensor_unit_surjective R L (maximalIdeal R) y
  change (1 : k) ⊗ₜ[R] a = y at ha
  let ba : d.ker := ⟨b a, LinearMap.congr_fun hd a⟩
  refine ⟨z + ba, Subtype.ext ?_⟩
  rw [residueCycleReduction_val]
  change (1 : k) ⊗ₜ[R] (z.val + b a) = x.val
  rw [TensorProduct.tmul_add, hxy, residueCycleReduction_val, ← ha, LinearMap.baseChange_tmul]

variable [IsArtinianRing R]

/-- If every residue cycle lifts, the image of the differential is a
direct summand of a flat target over a local Artinian ring. -/
theorem splitImage_of_residueCycleReduction_surjective [Module.Flat R N]
    (d : M →ₗ[R] N) (h : Function.Surjective (residueCycleReduction d)) :
    ∃ r : N →ₗ[R] d.range, r.comp d.range.subtype = .id := by
  let e := d.quotKerEquivRange
  let π := d.ker.mkQ
  let j := d.range.subtype.comp e.toLinearMap
  have hj : j.comp π = d := LinearMap.ext d.quotKerEquivRange_apply_mk
  have hj₀ : Function.Injective (j.baseChange k) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro q hq
    obtain ⟨x, rfl⟩ := LinearMap.baseChange_surjective k (Submodule.mkQ_surjective d.ker) q
    change j.baseChange k (π.baseChange k x) = 0 at hq
    have hx : (d.baseChange k) x = 0 := by
      rw [← hj, LinearMap.baseChange_comp, LinearMap.comp_apply]
      exact hq
    obtain ⟨z, hz⟩ := h ⟨x, hx⟩
    have hz' : (1 : k) ⊗ₜ[R] z.val = x := congrArg Subtype.val hz
    have hp : π z.val = 0 := (Submodule.Quotient.mk_eq_zero d.ker).mpr z.property
    change π.baseChange k x = 0
    rw [← hz', LinearMap.baseChange_tmul, hp, TensorProduct.tmul_zero]
  obtain ⟨s, hs⟩ := splitInjection_of_residue j hj₀
  refine ⟨e.toLinearMap.comp s, LinearMap.ext fun y => ?_⟩
  have hy := LinearMap.congr_fun hs (e.symm y)
  change s (d.range.subtype (e (e.symm y))) = e.symm y at hy
  rw [e.apply_symm_apply] at hy
  change e (s (d.range.subtype y)) = y
  rw [hy, e.apply_symm_apply]

end Langlands.Algebra
