import Mathlib.FieldTheory.IsSepClosed

/-!
# Semilinear endomorphisms of a separable closure are bijective

Let `Ω` be a separably closed field, separable over a subfield `F`. A ring endomorphism of `Ω`
that restricts on `F` to an automorphism of `F` is an automorphism of `Ω`.
-/

namespace Langlands.FieldTheory

open Polynomial

universe u v

/-- Let `Ω` be separably closed and separable over `F`, and let `μ` be a ring endomorphism of `Ω`
with `μ ∘ (F → Ω) = (F → Ω) ∘ μF` for an automorphism `μF` of `F`. Then `μ` is surjective: an
element `y` is a root of the image under `μ` of the separable polynomial obtained from its
minimal polynomial by `μF⁻¹`, which splits in `Ω`. -/
theorem surjective_of_comp_algebraMap {F : Type u} {Ω : Type v} [Field F] [Field Ω]
    [Algebra F Ω] [Algebra.IsSeparable F Ω] [IsSepClosed Ω] (μF : F ≃+* F) (μ : Ω →+* Ω)
    (h : μ.comp (algebraMap F Ω) = (algebraMap F Ω).comp μF.toRingHom) :
    Function.Surjective μ := by
  intro y
  have hsep : (minpoly F y).Separable := Algebra.IsSeparable.isSeparable F y
  have hq : (((minpoly F y).map μF.symm.toRingHom).map (algebraMap F Ω)).Separable :=
    hsep.map.map
  have hmap : (((minpoly F y).map μF.symm.toRingHom).map (algebraMap F Ω)).map μ =
      (minpoly F y).map (algebraMap F Ω) := by
    simp only [Polynomial.map_map]
    congr 1
    ext c
    simp only [RingHom.comp_apply]
    rw [show μ (algebraMap F Ω (μF.symm.toRingHom c)) =
        algebraMap F Ω (μF (μF.symm c)) from RingHom.congr_fun h (μF.symm c),
      RingEquiv.apply_symm_apply]
  have hroot : ((((minpoly F y).map μF.symm.toRingHom).map (algebraMap F Ω)).map μ).IsRoot y := by
    rw [hmap, IsRoot, eval_map_algebraMap, minpoly.aeval]
  exact (IsSepClosed.splits_of_separable _ hq).mem_range_of_isRoot hq.ne_zero hroot

/-- Under the hypotheses of `surjective_of_comp_algebraMap`, `μ` is bijective. -/
theorem bijective_of_comp_algebraMap {F : Type u} {Ω : Type v} [Field F] [Field Ω]
    [Algebra F Ω] [Algebra.IsSeparable F Ω] [IsSepClosed Ω] (μF : F ≃+* F) (μ : Ω →+* Ω)
    (h : μ.comp (algebraMap F Ω) = (algebraMap F Ω).comp μF.toRingHom) :
    Function.Bijective μ :=
  ⟨μ.injective, surjective_of_comp_algebraMap μF μ h⟩

end Langlands.FieldTheory
