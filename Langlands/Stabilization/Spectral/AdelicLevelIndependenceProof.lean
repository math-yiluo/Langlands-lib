import Langlands.Stabilization.Spectral.AdelicLevelIndependence
import Langlands.Stabilization.Spectral.AdelicCharacterIndependenceProof
import Langlands.Stabilization.Spectral.AdelicUnitTestProof

/-! # Simultaneous independence after enlargement of places -/

open Filter

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

universe v w

/-- Separation on compact-finite adelic tests with prescribed omitted units. -/
theorem adelicLevelIndependence : AdelicLevelIndependenceStatement.{v,w} := by
  intro F _ _ G _ _ D L hL hae hc I _ π hirr hneq
  let E := Submodule.span ℂ (Set.range fun i => (π i).character)
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hli := adelicCharacterIndependence F G D I π hirr hneq
  filter_upwards [(adelicUnitTest F G D L hL hae hc).2 E] with V hV
  apply linearIndependent_iff'.mpr
  intro s c hs
  apply linearIndependent_iff'.mp hli s c
  apply hV
  · exact E.sum_mem fun i _ => E.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h hh
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
      congrFun hs (⟨h, hh⟩ : {h : D.Test // IsUnitOff L V h.val})

end Langlands.Stabilization.Spectral
