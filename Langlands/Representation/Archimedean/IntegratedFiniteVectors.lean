import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.FiniteVectors
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Finite vectors from integrating a left-finite test

Left translation of a test function corresponds to acting on its weighted orbit integral.
The finite-dimensional space of translates therefore bounds the span of the output orbit.
-/

noncomputable section

open MeasureTheory
open scoped CompactlySupported

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : G →* E →L[ℂ] E) (hπ : IsContinuousRepresentation π)

include hπ in
/-- The orbit map weighted by a continuous, compactly supported test is integrable. -/
theorem integrable_testWeightedOrbit (f : C_c(G, ℂ)) (x : E) :
    Integrable (fun g : G => f g • π g x) ν := by
  have h : Continuous (fun g : G => f g • π g x) :=
    f.continuous.smul (hπ.comp (continuous_id.prodMk continuous_const))
  exact h.integrable_of_hasCompactSupport f.hasCompactSupport.smul_right

/-- For a fixed vector, its integrated orbit depends linearly on the compactly supported test. -/
def testWeightedOrbitMap (x : E) : C_c(G, ℂ) →ₗ[ℂ] E where
  toFun f := ∫ g, f g • π g x ∂ν
  map_add' f f' := by
    change (∫ g, (f g + f' g) • π g x ∂ν) =
      (∫ g, f g • π g x ∂ν) + ∫ g, f' g • π g x ∂ν
    simp only [add_smul]
    exact integral_add (integrable_testWeightedOrbit ν π hπ f x)
      (integrable_testWeightedOrbit ν π hπ f' x)
  map_smul' c f := by
    change (∫ g, (c * f g) • π g x ∂ν) = c • ∫ g, f g • π g x ∂ν
    simp only [mul_smul, integral_smul]

variable [IsTopologicalGroup G] [ν.IsMulLeftInvariant] [CompleteSpace E]

/-- The weighted orbit integral is `K`-finite if the ordinary functions
`g ↦ f(k⁻¹ g)` for `k ∈ K` span a finite-dimensional space. -/
theorem isFiniteVector_testWeightedOrbit_of_leftFinite (K : Subgroup G) (f : C_c(G, ℂ))
    (hf : FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : K => fun g : G => f ((k : G)⁻¹ * g))))
    (x : E) :
    FiniteVectors.IsFiniteVector
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (π.comp K.subtype))
      (testWeightedOrbitMap ν π hπ x f) := by
  let translate (k : K) : C_c(G, ℂ) :=
    ⟨⟨fun g => f ((k : G)⁻¹ * g), f.continuous.comp (continuous_const.mul continuous_id)⟩,
      f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (k : G)⁻¹)⟩
  let S := Submodule.span ℂ (Set.range translate)
  let coeFun : C_c(G, ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun u => u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hS : S.map coeFun =
      Submodule.span ℂ (Set.range fun k : K => fun g : G => f ((k : G)⁻¹ * g)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have : FiniteDimensional ℂ (S.map coeFun) := hS ▸ hf
  let inc : S →ₗ[ℂ] S.map coeFun :=
    (coeFun.comp S.subtype).codRestrict _ fun u => Submodule.mem_map_of_mem u.property
  have : FiniteDimensional ℂ S :=
    FiniteDimensional.of_injective inc fun u v h =>
      Subtype.ext (DFunLike.coe_injective (congrArg Subtype.val h))
  apply Submodule.finiteDimensional_of_le (S₂ := S.map (testWeightedOrbitMap ν π hπ x))
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  refine ⟨translate k, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
  change (∫ g, f ((k : G)⁻¹ * g) • π g x ∂ν) = π k (∫ g, f g • π g x ∂ν)
  rw [← integral_mul_left_eq_self _ (k : G),
    ← (π k).integral_comp_comm (integrable_testWeightedOrbit ν π hπ f x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f ((k : G)⁻¹ * ((k : G) * g)) • π ((k : G) * g) x = π k (f g • π g x)
  rw [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul]

end Langlands.Archimedean
