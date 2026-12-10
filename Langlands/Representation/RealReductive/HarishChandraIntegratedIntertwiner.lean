import Langlands.Analysis.NormalizedAverageApproximation
import Langlands.Representation.RealReductive.HarishChandraIntertwinerClosure
import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! # Integration on Harish-Chandra vectors -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors
open scoped Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (π : HilbertRepresentation.{v, w} G)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ] {χ : R.splitComponent →* ℂˣ}

/-- Slice integration depends linearly on the test. -/
def integratedOperatorLinear : TestFunction R χ →ₗ[ℂ] (π.Space →L[ℂ] π.Space) where
  toFun := integratedOperator π μ
  map_add' f q := ContinuousLinearMap.ext fun x => by
    change (∫ g : R.zeroGroup, (f.val g + q.val g) • π.action g x ∂μ) =
      (∫ g : R.zeroGroup, f.val g • π.action g x ∂μ) +
        ∫ g : R.zeroGroup, q.val g • π.action g x ∂μ
    simp only [add_smul, integral_add (integrable_testFunction_action π μ f x)
      (integrable_testFunction_action π μ q x)]
  map_smul' c f := ContinuousLinearMap.ext fun x => by
    change (∫ g : R.zeroGroup, (c * f.val g) • π.action g x ∂μ) =
      c • ∫ g : R.zeroGroup, f.val g • π.action g x ∂μ
    simp only [mul_smul, integral_smul]

local notation "K" => R.maximalCompact
local notation "Hπ" => harishChandraSpace R π.toFrechet

section LeftType

variable [μ.IsMulLeftInvariant] {d : ℕ} (a : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)
  (F : (Fin d → ℂ) →ₗ[ℂ] TestFunction R χ)
  (hF : ∀ (k : R.maximalCompact) (u : Fin d → ℂ) (g : R.zeroGroup),
    (F (a k *ᵥ u)).val g = (F u).val ((k : G)⁻¹ * g))

include hF in
private theorem integratedOperator_apply_leftType (k : K) (u : Fin d → ℂ) (x : π.Space) :
    integratedOperator π μ (F (a k *ᵥ u)) x =
      π.action k (integratedOperator π μ (F u) x) := by
  let k₀ : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  rw [integratedOperator_apply, integratedOperator_apply,
    ← (π.action k).integral_comp_comm (integrable_testFunction_action π μ (F u) x)]
  rw [← integral_mul_left_eq_self (fun g : R.zeroGroup =>
    (F (a k *ᵥ u)).val g • π.action g x) k₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have htranslate : (F (a k *ᵥ u)).val ((k : G) * g) = (F u).val g := by
    simpa only [Subgroup.coe_mul, show (k₀ : G) = (k : G) from rfl, inv_mul_cancel_left]
      using hF k u (k₀ * g)
  change (F (a k *ᵥ u)).val ((k : G) * g) • π.action ((k : G) * g) x =
    π.action k ((F u).val g • π.action g x)
  rw [htranslate, map_mul, mul_apply_eq_comp, map_smul]

include hF in
private def integratedOperatorLeftTypeIntertwiner (x : π.Space) :
    intertwinersOf (π.action.comp R.maximalCompact.subtype) d a :=
  ⟨(LinearMap.applyₗ x).comp
      ((ContinuousLinearMap.coeLM ℂ).comp ((integratedOperatorLinear π μ).comp F)),
    fun k u => integratedOperator_apply_leftType π μ a F hF k u x⟩

include hF in
/-- The integrated operator of a test in a continuous finite left translation
type has finite-dimensional range, contained in the Harish-Chandra space. -/
theorem integratedOperator_range_of_leftType (ha : Continuous a)
    (hadm : IsAdmissibleLC π.action K) (u : Fin d → ℂ) :
    FiniteDimensional ℂ (integratedOperator π μ (F u)).toLinearMap.range ∧
      (integratedOperator π μ (F u)).toLinearMap.range ≤ Hπ := by
  let S := intertwinersOf (π.action.comp R.maximalCompact.subtype) d a
  let ev : S →ₗ[ℂ] π.Space :=
    (LinearMap.applyₗ u).comp S.subtype
  let : FiniteDimensional ℂ S := finiteDimensional_intertwinersOf R π.toFrechet hadm d a ha
  constructor
  · apply Submodule.finiteDimensional_of_le (S₂ := ev.range)
    rintro _ ⟨x, rfl⟩
    exact ⟨integratedOperatorLeftTypeIntertwiner π μ a F hF x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadm]
    let T := integratedOperatorLeftTypeIntertwiner π μ a F hF x
    change FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : K => π.action k (T.val u)))
    apply Submodule.finiteDimensional_of_le (S₂ := T.val.range)
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    exact ⟨a k *ᵥ u, T.property k u⟩

end LeftType

section Intertwiner

variable (τ : HilbertRepresentation.{v, w} G)
  (hπ : IsAdmissibleLC π.action R.maximalCompact) (hτ : IsAdmissibleLC τ.action R.maximalCompact)
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {σ : Representation ℂ R.maximalCompact (harishChandraSpace R τ.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
  {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R τ.toFrechet)}
  (hHCπ : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
  (hHCτ : IsHarishChandraModuleOf R τ.toFrechet σ dτ)
  (A : harishChandraSpace R π.toFrechet →ₗ[ℂ] harishChandraSpace R τ.toFrechet)
  (hK : ∀ k x, A (ρ k x) = σ k (A x)) (hL : ∀ X x, A (dπ X x) = dτ X (A x))

include hπ hτ hHCπ hHCτ hK hL in
/-- When the two integrated operators send a graph vector into the
Harish-Chandra spaces, the resulting vector belongs to the algebraic graph. -/
theorem integratedOperator_intertwines_harishChandra (f : TestFunction R χ) (x y : Hπ)
    (z : harishChandraSpace R τ.toFrechet)
    (hy : integratedOperator π μ f x.val = y.val)
    (hz : integratedOperator τ μ f (A x).val = z.val) : z = A y := by
  let W : Submodule ℂ (π.Space × τ.Space) := harishChandraGraphClosure hπ hτ A
  have hx : (x.val, (A x).val) ∈ W :=
    (mem_harishChandraGraphClosure_iff hπ hτ A hHCπ hHCτ hK x (A x)).2 rfl
  let U (g : R.zeroGroup) := f.val (g : G) • π.action g x.val
  let V (g : R.zeroGroup) := f.val (g : G) • τ.action g (A x).val
  have hU : Integrable U μ := integrable_testFunction_action π μ f x.val
  have hV : Integrable V μ := integrable_testFunction_action τ μ f (A x).val
  have hUV := hU.prodMk hV
  have hpair : (∫ g, (U g, V g) ∂μ) = (y.val, z.val) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℂ π.Space τ.Space).integral_comp_comm hUV).symm.trans hy
    · exact ((ContinuousLinearMap.snd ℂ π.Space τ.Space).integral_comp_comm hUV).symm.trans hz
  have hW : IsClosed (W : Set (π.Space × τ.Space)) := by
    unfold W harishChandraGraphClosure
    exact isClosed_closure
  have hw : (y.val, z.val) ∈ W := hpair ▸ NormalizedAverage.integral_mem_of_isClosed
    W hW hUV (fun g =>
      W.smul_mem (f.val g) (harishChandraGraphClosure_invariant hπ hτ A hHCπ hHCτ hK hL
        (g : G) (x.val, (A x).val) hx))
  exact (mem_harishChandraGraphClosure_iff hπ hτ A hHCπ hHCτ hK y z).1 hw

end Intertwiner

end Langlands.RealReductive
