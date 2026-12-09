import Langlands.Representation.RealReductive.CartanSubgroupRankOneStatement
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.RegularHaar

/-! # Structure of Cartan subgroups in split rank at most one -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

theorem cartanSubgroupRankOneStatement : CartanSubgroupRankOneStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R hR _
  have hI := connectedRealPointsInnerType A G R hR
  refine ⟨⟨fun _ hh => R.exists_thetaStableCartan_conj hI hh,
    R.exists_finset_cartanSubalgebra_conj hI⟩, ?_, ?_,
    fun _ hh => R.finite_cartanWeylGroup_of_innerType hI hh⟩
  · intro h hh
    exact ⟨fun _ hx _ hy => (R.commute_of_mem_cartanSubgroup hR hh.1 hx hy).eq,
      R.isCompact_cartanCompactPart h, R.cartanSplitSubspace h, rfl,
      R.exists_cartanSubgroupPolar hh⟩
  · refine ⟨R.isOpen_regularZeroGroup, fun μ hμ => ?_, ?_⟩
    · let : μ.IsHaarMeasure := hμ
      exact R.ae_isRegular_zeroGroup hR μ
    · intro γ hγ
      have hh := R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR hγ
      have hmem := R.mem_cartanSubgroup_fixedSubalgebra γ
      refine ⟨hh, hmem, ?_, ?_, R.relIndex_cartanSubgroup_fixedSubalgebra_ne_zero hR hγ⟩
      · intro h hh' hγh
        rw [R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hγ hh' hγh]
      · intro x hx
        exact Subgroup.mem_centralizer_singleton_iff.mpr
          (R.commute_of_mem_cartanSubgroup hR hh hx hmem).eq

end Langlands.RealReductive
