import Langlands.Endoscopy.Weighted.HyperspecialUnit

/-! # Kernel and range of `ad x` for a point with nonzero discriminant

For a point `x` of a finite-dimensional Lie algebra whose discriminant `lieDiscriminant K x`
(the determinant of `ad x` modulo its kernel) is nonzero, the kernel and the range of `ad x` are
complementary. A point `z` commuting with `x` acts on the range of `ad x`, and when its kernel is
the kernel of `ad x` its discriminant is the determinant of that action. -/

namespace Langlands.Endoscopy.LieKernel.WeylLinear

open Langlands.Endoscopy.Weighted

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- When the discriminant of `x` is nonzero, the kernel and the range of `ad x` are disjoint. -/
theorem disjoint_ker_range [FiniteDimensional K L] {x : L} (hx : lieDiscriminant K x ≠ 0) :
    Disjoint (LinearMap.ker (LieAlgebra.ad K L x)) (LinearMap.range (LieAlgebra.ad K L x)) := by
  have hA : LinearMap.ker (LieAlgebra.ad K L x) ≤
      (LinearMap.ker (LieAlgebra.ad K L x)).comap (LieAlgebra.ad K L x) := by
    intro y hy
    change LieAlgebra.ad K L x y ∈ LinearMap.ker (LieAlgebra.ad K L x)
    rw [LinearMap.mem_ker.mp hy]
    exact Submodule.zero_mem _
  have hdet : LinearMap.det ((LinearMap.ker (LieAlgebra.ad K L x)).mapQ
      (LinearMap.ker (LieAlgebra.ad K L x)) (LieAlgebra.ad K L x) hA) ≠ 0 := hx
  have hunit := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj := ((Module.End.isUnit_iff _).mp hunit).injective
  rw [Submodule.disjoint_def]
  rintro v hv ⟨w, rfl⟩
  have h1 : (LinearMap.ker (LieAlgebra.ad K L x)).mapQ (LinearMap.ker (LieAlgebra.ad K L x))
      (LieAlgebra.ad K L x) hA (Submodule.Quotient.mk w) =
      (LinearMap.ker (LieAlgebra.ad K L x)).mapQ (LinearMap.ker (LieAlgebra.ad K L x))
      (LieAlgebra.ad K L x) hA 0 := by
    rw [Submodule.mapQ_apply, map_zero, Submodule.Quotient.mk_eq_zero]
    exact hv
  have h2 := hinj h1
  rw [Submodule.Quotient.mk_eq_zero] at h2
  exact LinearMap.mem_ker.mp h2

/-- When the discriminant of `x` is nonzero, the kernel and the range of `ad x` are
complementary. -/
theorem isCompl_ker_range [FiniteDimensional K L] {x : L} (hx : lieDiscriminant K x ≠ 0) :
    IsCompl (LinearMap.ker (LieAlgebra.ad K L x)) (LinearMap.range (LieAlgebra.ad K L x)) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr (disjoint_ker_range hx)
  rw [add_comm, LinearMap.finrank_range_add_finrank_ker]

/-- If `z` commutes with `x`, then `ad z` preserves the range of `ad x`. -/
theorem lie_mem_range {x z : L} (hzx : ⁅z, x⁆ = 0) {v : L}
    (hv : v ∈ LinearMap.range (LieAlgebra.ad K L x)) :
    LieAlgebra.ad K L z v ∈ LinearMap.range (LieAlgebra.ad K L x) := by
  obtain ⟨w, rfl⟩ := hv
  refine ⟨⁅z, w⁆, ?_⟩
  simp only [LieAlgebra.ad_apply]
  rw [leibniz_lie z x w, hzx, zero_lie, zero_add]

/-- If `z` commutes with `x` and `ad z` has the same kernel as `ad x`, complementary to the range
of `ad x`, then the discriminant of `z` is the determinant of `ad z` on the range of `ad x`. -/
theorem lieDiscriminant_eq_det [FiniteDimensional K L] {x z : L} (hzx : ⁅z, x⁆ = 0)
    (hc : IsCompl (LinearMap.ker (LieAlgebra.ad K L x)) (LinearMap.range (LieAlgebra.ad K L x)))
    (hk : LinearMap.ker (LieAlgebra.ad K L z) = LinearMap.ker (LieAlgebra.ad K L x)) :
    lieDiscriminant K z = LinearMap.det ((LieAlgebra.ad K L z).restrict
      (fun _ hv => lie_mem_range (K := K) hzx hv) :
        Module.End K (LinearMap.range (LieAlgebra.ad K L x))) := by
  have hc' : IsCompl (LinearMap.ker (LieAlgebra.ad K L z))
      (LinearMap.range (LieAlgebra.ad K L x)) := by
    rw [hk]
    exact hc
  have hA : LinearMap.ker (LieAlgebra.ad K L z) ≤
      (LinearMap.ker (LieAlgebra.ad K L z)).comap (LieAlgebra.ad K L z) := by
    intro y hy
    change LieAlgebra.ad K L z y ∈ LinearMap.ker (LieAlgebra.ad K L z)
    rw [LinearMap.mem_ker.mp hy]
    exact Submodule.zero_mem _
  have hd : lieDiscriminant K z = LinearMap.det ((LinearMap.ker (LieAlgebra.ad K L z)).mapQ
      (LinearMap.ker (LieAlgebra.ad K L z)) (LieAlgebra.ad K L z) hA) := rfl
  rw [hd, ← LinearMap.det_conj _ (Submodule.quotientEquivOfIsCompl _ _ hc')]
  refine congrArg LinearMap.det (LinearMap.ext fun v => ?_)
  have hmem := lie_mem_range (K := K) hzx v.property
  exact Submodule.quotientEquivOfIsCompl_apply_mk_right hc' ⟨_, hmem⟩

end Langlands.Endoscopy.LieKernel.WeylLinear
