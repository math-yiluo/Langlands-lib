import Langlands.Global.CommutingPencil
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Coprime.Basic

/-! # The ideal of shear determinants -/
noncomputable section
set_option autoImplicit false
open Module Set
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M]
local notation "E" => Module.End R M

/-- The determinant of the shear with the two free parameters `r` and `s`
and the quadratic correction required by a hyperbolic plane. -/
def shearDet (X Y Z T : E) (r s : R) : R :=
  (linearShear X Y Z T r (-r ^ 2 * (algebraMap ℚ R ((2 : ℚ)⁻¹))) s).det

variable (X Y Z T : Module.End R M) (hT : IsUnit T) (hx : Commute T X) (hy : Commute T Y)
    (hz : Commute T Z) (h : IsCoprime X.det Y.det)

/-- The image of the determinant depends only on the images of both parameters. -/
theorem shearDet_map_congr {K : Type*} [CommRing K] (f : R →+* K)
    {r s r' s' : R} (hr : f r = f r') (hs : f s = f s') :
    f (shearDet X Y Z T r s) = f (shearDet X Y Z T r' s') := by
  let : Algebra R K := f.toAlgebra
  let C := Module.End.baseChangeHom R K M
  have hd (g : E) : (C g).det = f g.det := LinearMap.det_baseChange _
  have he (a b : R) (h : f a = f b) (g : E) : a • C g = b • C g := by
    change algebraMap R K a = algebraMap R K b at h
    rw [← IsScalarTower.algebraMap_smul K a, h, IsScalarTower.algebraMap_smul]
  simp only [shearDet, ← hd, linearShear, map_add, map_smul, he r r' hr]
  rw [he (-(r ^ 2) * algebraMap ℚ R ((2 : ℚ)⁻¹)) (-(r' ^ 2) * algebraMap ℚ R ((2 : ℚ)⁻¹)) (by simp only [map_mul,map_neg,map_pow,hr])]
  rw [he s s' hs]

include hT hx hy hz h in
private theorem shearDet_field (K : Type*) [Field K] [Algebra R K] :
    ∃ r s : ℚ, algebraMap R K (shearDet X Y Z T (algebraMap ℚ R r) (algebraMap ℚ R s)) ≠ 0 := by
  let q := (algebraMap R K).comp (algebraMap ℚ R)
  let C := Module.End.baseChangeHom R K M
  have hd (f : E) : (C f).det = algebraMap R K f.det := LinearMap.det_baseChange _
  have he : IsUnit (C X) ∨ IsUnit (C Y) := by
    rw [LinearMap.isUnit_iff_isUnit_det,LinearMap.isUnit_iff_isUnit_det,hd,hd]
    by_cases h0 : algebraMap R K X.det = 0
    · have h' := h.map (algebraMap R K)
      rw [h0,isCoprime_zero_left] at h'
      exact .inr h'
    · exact .inl (isUnit_iff_ne_zero.mpr h0)
  obtain ⟨r,s,hu⟩ := exists_unit_shear q q.injective ⟨0,map_zero q⟩
    (fun r => -(q r) ^ 2 * q ((2 : ℚ)⁻¹)) (C X) (C Y) (C Z) (C T)
    (hT.map C) (hx.map C) (hy.map C) (hz.map C) he
  refine ⟨r,s,?_⟩
  rw [shearDet, ← hd, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det]
  simp only [linearShear,map_add,map_smul,map_mul] at *
  simpa only [q, RingHom.comp_apply, ← map_pow, ← map_neg, ← map_mul,
    IsScalarTower.algebraMap_smul] using hu

include hT hx hy hz h in
/-- Coprimality of the first two determinants gives a finite Bézout identity
among determinants at rational parameters. -/
theorem exists_shearDet_combination :
    ∃ (S : Finset (ℚ × ℚ)) (b : ℚ × ℚ → R),
      ∑ p ∈ S, b p * shearDet X Y Z T (algebraMap ℚ R p.1) (algebraMap ℚ R p.2) = 1 := by
  let D := fun p : ℚ × ℚ => shearDet X Y Z T (algebraMap ℚ R p.1) (algebraMap ℚ R p.2)
  have ht : Ideal.span (range D) = ⊤ := by
    by_contra hn
    obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hn
    let : Field (R ⧸ I) := Ideal.Quotient.field I
    obtain ⟨r,s,hr⟩ := shearDet_field X Y Z T hT hx hy hz h (R ⧸ I)
    exact hr (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (mem_range_self (r,s)))))
  have ho : (1 : R) ∈ Submodule.span R (range D) := by
    change (1 : R) ∈ Ideal.span (range D)
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ho
  exact ⟨b.support,b,hb⟩

end Langlands.Global.WeilSiegel
